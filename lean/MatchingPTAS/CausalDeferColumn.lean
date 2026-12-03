import MatchingPTAS.CausalBoundaryFields
import MatchingPTAS.CausalStampedContinuation

/-! In a frozen-slot test its own entire private field may be drawn after
every preceding window, while leaving all other slots and all continuations
unchanged. The statement is an equality of the complete output laws. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical
variable {n k cap b m : ℕ} {A S T : Type}

private theorem update_head (x v : A) (t : Fin k→A) :
    Function.update (Fin.cons x t : Fin (k+1)→A) 0 v=(Fin.cons v t : Fin (k+1)→A) := by
  funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [Function.update]

private theorem update_tail (x v : A) (t : Fin k→A) (j : Fin k) :
    Function.update (Fin.cons x t : Fin (k+1)→A) j.succ v=(Fin.cons x (Function.update t j v) : Fin (k+1)→A) := by
  funext i;refine Fin.cases ?_ (fun l=>?_) i
  · have ne : (0:Fin (k+1))≠j.succ:=Fin.ne_of_val_ne (by simp)
    simp [Function.update,ne]
  · by_cases same : l=j <;> simp [Function.update,same]

theorem redraw_field (p : Fin k→PMF A) (j : Fin k) :
    (independentFields p).bind (fun t=>(p j).map (fun v=>Function.update t j v))=independentFields p := by
  induction k with
  | zero=>exact j.elim0
  | succ k ih=>
    refine Fin.cases ?_ (fun i=>?_) j
    · simp only [independentFields,PMF.bind_bind,PMF.bind_map,Function.comp_def,update_head]
      let μ:=independentFields (fun i : Fin k=>p i.succ)
      change (p 0).bind (fun _=>μ.bind (fun t=>(p 0).map (fun v=>(Fin.cons v t : Fin (k+1)→A))))=_
      rw [PMF.bind_const]
      exact PMF.bind_comm μ (p 0) (fun t v=>PMF.pure (Fin.cons v t : Fin (k+1)→A))
    · simp only [independentFields,PMF.bind_bind,PMF.bind_map,Function.comp_def,update_tail]
      congr 1;funext x
      let tail:=independentFields (fun l : Fin k=>p l.succ)
      calc
        _=(tail.bind (fun t=>(p i.succ).map (Function.update t i))).map (fun t=>(Fin.cons x t : Fin (k+1)→A)) := by
          simp only [tail,PMF.map_bind,PMF.map_comp,Function.comp_def]
        _=_:=by rw [show tail.bind (fun t=>(p i.succ).map (Function.update t i))=tail from ih _ i]

def patchField (t : Fin m→Fin k→A) (j : Fin k) (v : Fin m→A) :=
  transposeTable (Function.update (transposeTable t) j v)

theorem patch_dates (D : ℕ) (rate : Fin k→ℕ→ℚ) (j : Fin k) :
    let μ:=independentFields (fun _ : Fin m=>fieldsFor D rate)
    μ.bind (fun all=>(dates D m (rate j)).map (patchField all j))=μ := by
  intro μ
  let p:=fun q : Fin k=>dates D m (rate q)
  have ix : μ.map transposeTable=independentFields p:=transpose_law _
  have back : (independentFields p).map transposeTable=μ := by
    rw [←ix,PMF.map_comp];exact PMF.map_id _
  calc
    _=((μ.map transposeTable).bind (fun all=>(p j).map (Function.update all j))).map transposeTable := by
      simp only [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,p]
      rfl
    _=μ:=by rw [ix,redraw_field,back]

theorem later_column {D : ℕ} (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n ↪ Fin m) (cut : ℕ) (j : Fin k) (later : cut≤j.val) (ss : List (Window k×Request))
    (cold : ∀w∈ss.map Prod.fst,∀u : Fin k,cut≤u.val → freezer w≠some (c.group u))
    (h : FullHistory n k cap b) (before : blank cut h) (U : Finset (Record n))
    (future : (Fin m→EdgeTicket k D)→(FullHistory n k cap b×Finset (Record n))→PMF T) :
    let law:=independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)
    let past:=fun t=>stateBefore (fun x=>id x.edge) (fun w s xs=>staticCell c guard D id t w (PMF.pure s) xs) ss h U
    law.bind (fun t=>(past t).bind (future t))=law.bind (fun t=>(past t).bind (fun a=>
      (dates D m (c.prefixRates j)).bind (fun v=>future (patchField t j v) a))) := by
  intro law past
  let col:=dates D m (c.prefixRates j)
  have eq (t : Fin m→EdgeTicket k D) (v : Fin m→Fin (D+2)→Bool) : past (patchField t j v)=past t := by
    apply cutoff_past_law _ _ _ _ _ _ _ _ ss cold _ before
    intro e u hu
    have ne : u≠j:=by rintro rfl;omega
    simp [patchField,transposeTable,Function.update_of_ne ne]
  calc
    _=(law.bind (fun t=>col.map (patchField t j))).bind (fun t=>(past t).bind (future t)) := by
      rw [show law.bind (fun t=>col.map (patchField t j))=law from patch_dates D c.prefixRates j]
    _=_:=by
      simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,eq]
      congr 1;funext t
      exact PMF.bind_comm _ _ _

end MatchingPTAS.CausalCall
