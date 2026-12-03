import MatchingPTAS.StageProjection

/-! Sampling old hash bits on demand and preassigning an independent
random table to all original labels agree in law for every chronological
execution, even if each action uses the entire current state. Only the
distinct labels in the physical input are needed for the coupling. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Concentration
variable {m : ℕ} {A S X : Type*} [Fintype A]

def follow : {q : ℕ} → (Fin q → A) → (Fin q → S → A → S) → S → S
  | 0,_,_,s => s
  | q+1,t,next,s => follow (fun i : Fin q=>t i.succ) (fun i=>next i.succ) (next 0 s (t 0))

def sequential : {q : ℕ} → (Fin q → PMF A) → (Fin q → S → A → S) → S → PMF S
  | 0,_,_,s => PMF.pure s
  | q+1,μ,next,s => (μ 0).bind (fun a=>sequential (fun i : Fin q=>μ i.succ)
        (fun i=>next i.succ) (next 0 s a))

open scoped Classical in
theorem sequential_atom {q : ℕ} (μ : Fin q → PMF A) (next : Fin q→S→A→S) (s v : S) :
    ((sequential μ next s) v).toReal=
      productMean μ (fun t => if follow t next s=v then (1:ℝ) else 0) := by
  classical
  induction q generalizing s with
  | zero =>
    dsimp only [sequential,productMean,follow]
    by_cases hv : s=v
    · simp [PMF.pure_apply,hv]
    · simp [PMF.pure_apply,hv,Ne.symm hv]
  | succ q ih =>
    rw [sequential,PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum (fun a _ =>
      ENNReal.mul_ne_top ((μ 0).apply_ne_top _) ((sequential _ _ _).apply_ne_top _))]
    unfold productMean oneMean
    apply sum_congr rfl
    intro a _
    rw [ENNReal.toReal_mul,ih]
    simp [follow]

open scoped Classical in
/-- Fix the stream order and the previous private tape. A frozen
per-label table can now be exposed before running any future clock
conditioning, with precisely the output law of on-demand evaluation.
The initial state can encode all prior selectors and their caps. -/
theorem lazy_original_table {q : ℕ} (μ : Fin m → PMF A) (labels : Fin q ↪ Fin m)
    (step : Fin q→S→A→S) (s v : S) :
    ((sequential (fun i=>μ (labels i)) step s) v).toReal=
      productMean μ (fun table => if follow (fun i=>table (labels i)) step s=v then (1:ℝ) else 0) := by
  rw [sequential_atom]
  exact (coordinate_projection μ labels (fun t=>if follow t step s=v then (1:ℝ) else 0)).symm

end MatchingPTAS.CausalCall
