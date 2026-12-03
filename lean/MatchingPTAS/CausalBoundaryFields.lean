import MatchingPTAS.CausalWindowState
import MatchingPTAS.CausalBlankFields

/-! Before a numbered training freeze, the full original-record order
inside previous windows may be exposed without exposing any bit of the
current or later private acceptance columns. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical
variable {n k cap b m : ℕ}

def cellOps (w : Window k) (rows : List (Record n)) : List (Op (Window k) (Record n)) :=
  .boundary w::rows.map (.arrival (some w))

def prefixTape (id : Edge n ↪ Fin m) :
    List (Window k×Request)→Finset (Record n)→PMF (List (Op (Window k) (Record n)) × Finset (Record n))
  | [],U=>PMF.pure ([],U)
  | (w,q)::ss,U=>
    (independentFields (fun _ : Fin m=>Resources.coin (requestFraction q))).bind (fun z=>
      let V:=markedSubset (fun (x : Record n)=>id x.edge) U z
      (orderKernel V).bind (fun xs=>(prefixTape id ss (U \ V)).map (fun a=>(cellOps w xs++a.1,a.2))))

theorem prefix_ops_fixed (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (t : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (h : FullHistory n k cap b) (U : Finset (Record n)) :
    stateBefore (fun x=>id x.edge) (fun w s xs=>staticCell c guard D id t w (PMF.pure s) xs) ss h U=
      (prefixTape id ss U).bind (fun a=>(staticRun c guard D id t a.1 (PMF.pure h)).map (fun y=>(y,a.2))) := by
  induction ss generalizing h U with
  | nil=>simp [stateBefore,prefixTape,staticRun,fixedOps,PMF.pure_bind,PMF.pure_map]
  | cons u us ih=>
    obtain ⟨w,q⟩:=u
    simp only [stateBefore,prefixTape,PMF.bind_bind,PMF.bind_map,Function.comp_def]
    congr 1;funext z;congr 1;funext xs
    let V:=markedSubset (fun (x : Record n)=>id x.edge) U z
    let Q:=staticCell c guard D id t w (PMF.pure h) xs
    let L:=prefixTape id us (U \ V)
    simp_rw [ih]
    change Q.bind (fun y=>L.bind (fun a=>(staticRun c guard D id t a.1 (PMF.pure y)).map (fun f=>(f,a.2))))=_
    rw [PMF.bind_comm Q L]
    congr 1;funext a
    rw [static_append,←PMF.map_bind]
    congr 1
    simp only [Q,staticCell,cellOps,staticRun,PMF.pure_bind]

theorem tape_off (c : CopyCode n k cap b) (cut : ℕ) (id : Edge n ↪ Fin m) (ss : List (Window k×Request))
    (cold : ∀w∈ss.map Prod.fst,∀j : Fin k,cut≤j.val → freezer w≠some (c.group j))
    (U : Finset (Record n)) (out) (can : out∈(prefixTape id ss U).support) :
    ∀op∈out.1,noLaterActivation c cut op := by
  induction ss generalizing U out with
  | nil=>simp [prefixTape] at can;subst out;simp
  | cons z ss ih=>
    obtain ⟨w,q⟩:=z
    obtain ⟨_,_,ord⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
    obtain ⟨xs,_,run⟩:=(PMF.mem_support_bind_iff _ _ _).mp ord
    obtain ⟨out,hout,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp run
    intro op incl;rcases List.mem_append.mp incl with first | tail
    · rcases List.mem_cons.mp first with rfl | arr
      · exact cold w List.mem_cons_self
      · obtain ⟨_,_,rfl⟩:=List.mem_map.mp arr;trivial
    · exact ih (fun j hj=>cold j (List.mem_cons_of_mem _ hj)) _ _ hout op tail

theorem cutoff_past_law (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D cut : ℕ) (id : Edge n ↪ Fin m)
    (t u : Fin m→EdgeTicket k D) (same : ∀e j,j.val<cut→t e j=u e j) (ss : List (Window k×Request))
    (cold : ∀w∈ss.map Prod.fst,∀j : Fin k,cut≤j.val → freezer w≠some (c.group j))
    (h : FullHistory n k cap b) (before : blank cut h) (U : Finset (Record n)) :
    stateBefore (fun x=>id x.edge) (fun w s xs=>staticCell c guard D id t w (PMF.pure s) xs) ss h U=
      stateBefore (fun x=>id x.edge) (fun w s xs=>staticCell c guard D id u w (PMF.pure s) xs) ss h U := by
  rw [prefix_ops_fixed,prefix_ops_fixed]
  apply PMF.ext;intro out
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr;intro a
  by_cases possible : a∈(prefixTape id ss U).support
  · have eq:=future_fields_blind c guard D cut id t u same a.1 (tape_off c cut id ss cold U a possible) h before
    simp only [staticRun,PMF.pure_bind,eq]
  · simp [((prefixTape id ss U).apply_eq_zero_iff a).mpr possible]

theorem chronological_cold {D : ℕ} (period : ℕ) (pos : 0<D) (c : CopyCode n k cap b)
    (cfg : c.group=startSlot D) (ss : List (Window k×Request))
    (old : ∀g∈(ss.map Prod.fst).filterMap freezer,g.val<period*D) :
    ∀w∈ss.map Prod.fst,∀j : Fin k, period*D≤j.val → freezer w≠some (c.group j) := by
  intro w hw j after eq
  have hit : c.group j∈(ss.map Prod.fst).filterMap freezer:=List.mem_filterMap.mpr ⟨w,hw,eq⟩
  have early:=old _ hit
  rw [cfg] at early
  have min : period ≤ j.val/D:=(Nat.le_div_iff_mul_le pos).mpr after
  exact not_lt_of_ge (Nat.mul_le_mul_right D min) early

end MatchingPTAS.CausalCall
