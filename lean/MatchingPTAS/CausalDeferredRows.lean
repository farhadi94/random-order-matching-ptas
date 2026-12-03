import MatchingPTAS.CausalStaticTickets
import MatchingPTAS.CausalColorSlots

/-! A stochastic physical program may draw a single table before exposing
any clock. It reads one row at each distinct original label. Its other
operations may consume arbitrary fresh randomness and depend on all past
observations. The complete resulting state has the on-demand law. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Concentration
open scoped Classical
variable {A S J : Type} {m : ℕ}

theorem project_fields [Fintype A] {u v : ℕ} (p : Fin v → PMF A) (ids : Fin u ↪ Fin v) :
    (independentFields p).map (fun t i=>t (ids i))=independentFields (fun i=>p (ids i)) := by
  apply PMF.ext;intro z
  have left:=fields_atom p (fun t i=>t (ids i)) z
  have right:=fields_atom (fun i=>p (ids i)) id z
  rw [PMF.map_id] at right
  rw [←ENNReal.ofReal_toReal (PMF.apply_ne_top _ z),←ENNReal.ofReal_toReal (PMF.apply_ne_top (independentFields (fun i=>p (ids i))) z)]
  congr 1
  rw [left,right]
  exact coordinate_projection p ids (fun t=>@ite ℝ (t=z) (Classical.propDecidable _) 1 0)

theorem equal_rows (p : PMF A) (r : ℕ) :
    (independentFields (fun _ : Fin r=>p)).map List.ofFn=draws (List.replicate r p) := by
  induction r with
  | zero=>simp [independentFields,draws,PMF.pure_map]
  | succ r ih=>
    rw [List.replicate_succ,draws,independentFields,PMF.map_bind]
    congr 1;funext x
    rw [←ih,PMF.map_comp,PMF.map_comp]
    congr 1;funext z
    simp [List.ofFn_succ]

theorem rows_at_originals [Fintype A] (p : PMF A) (keys : List (Fin m)) (once : keys.Nodup) :
    (independentFields (fun _ : Fin m=>p)).map (fun table=>keys.map table)=draws (List.replicate keys.length p) := by
  let ids : Fin keys.length ↪ Fin m:=⟨fun i=>keys[i.val],fun _ _ eq=>Fin.ext (once.getElem_inj_iff.mp eq)⟩
  have eq (t : Fin m → A) : keys.map t=List.ofFn (fun i=>t (ids i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj;simp only [List.getElem_map,List.getElem_ofFn];rfl
  rw [show (fun table : Fin m → A=>keys.map table)=List.ofFn ∘ (fun table i=>table (ids i)) from funext eq,
    ←PMF.map_comp,project_fields,equal_rows]

inductive RandomOp (J : Type) (m : ℕ)
  | boundary (label : J)
  | arrival (id : Fin m) (label : J)

def rowKeys : List (RandomOp J m) → List (Fin m)
  | []=>[]
  | .boundary _::ops=>rowKeys ops
  | .arrival i _::ops=>i::rowKeys ops

def randomOps (coin : PMF A) (boundary : J → S → PMF S) (visit : J → S → A → PMF S) :
    List (RandomOp J m) → S → PMF S
  | [],s=>PMF.pure s
  | .boundary j::ops,s=>(boundary j s).bind (randomOps coin boundary visit ops)
  | .arrival _ j::ops,s=>coin.bind (fun row=>(visit j s row).bind (randomOps coin boundary visit ops))

def rowOps (boundary : J → S → PMF S) (visit : J → S → A → PMF S) :
    List (RandomOp J m) → List A → S → PMF S
  | [],_,s=>PMF.pure s
  | .boundary j::ops,rows,s=>(boundary j s).bind (rowOps boundary visit ops rows)
  | .arrival _ _::_,[],s=>PMF.pure s
  | .arrival _ j::ops,row::rows,s=>(visit j s row).bind (rowOps boundary visit ops rows)

def fixedOps (boundary : J → S → PMF S) (visit : J → S → A → PMF S) (table : Fin m → A) :
    List (RandomOp J m) → S → PMF S
  | [],s=>PMF.pure s
  | .boundary j::ops,s=>(boundary j s).bind (fixedOps boundary visit table ops)
  | .arrival i j::ops,s=>(visit j s (table i)).bind (fixedOps boundary visit table ops)

theorem fixed_row_ops (boundary : J → S → PMF S) (visit : J → S → A → PMF S) (table : Fin m → A)
    (ops : List (RandomOp J m)) (s : S) : fixedOps boundary visit table ops s=
      rowOps boundary visit ops ((rowKeys ops).map table) s := by
  induction ops generalizing s with
  | nil=>rfl
  | cons op ops ih=>cases op <;> simp only [fixedOps,rowKeys,rowOps,List.map_cons] <;> rw [funext ih]

theorem lazy_rows (p : PMF A) (boundary : J → S → PMF S) (visit : J → S → A → PMF S)
    (ops : List (RandomOp J m)) (s : S) :
    (draws (List.replicate (rowKeys ops).length p)).bind (fun rows=>rowOps boundary visit ops rows s)=randomOps p boundary visit ops s := by
  induction ops generalizing s with
  | nil=>simp [rowKeys,draws,rowOps,randomOps]
  | cons op ops ih=>
    cases op with
    | boundary j=>
      simp only [rowKeys,rowOps,randomOps]
      rw [PMF.bind_comm]
      congr 1;funext t;exact ih t
    | arrival i j=>
      simp only [rowKeys,List.length_cons,List.replicate_succ,draws,PMF.bind_bind,PMF.bind_map,Function.comp_def,rowOps,randomOps]
      congr 1;funext row
      rw [PMF.bind_comm]
      congr 1;funext t;exact ih t

theorem immutable_original_rows [Fintype A] (p : PMF A) (boundary : J → S → PMF S) (visit : J → S → A → PMF S)
    (ops : List (RandomOp J m)) (once : (rowKeys ops).Nodup) (s : S) :
    (independentFields (fun _ : Fin m=>p)).bind (fun table=>fixedOps boundary visit table ops s)=
      randomOps p boundary visit ops s := by
  simp_rw [fixed_row_ops]
  have factor : ((independentFields (fun _ : Fin m=>p)).bind (fun table=>rowOps boundary visit ops ((rowKeys ops).map table) s))=
      ((independentFields (fun _ : Fin m=>p)).map (fun table=>(rowKeys ops).map table)).bind (fun rows=>rowOps boundary visit ops rows s) := by
    rw [PMF.bind_map];rfl
  rw [factor,rows_at_originals p _ once,lazy_rows]

end MatchingPTAS.CausalCall
