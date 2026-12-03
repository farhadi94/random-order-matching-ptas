import MatchingPTAS.ResourceSerialOriginalSpace
import MatchingPTAS.ResourceSerialFixedMenu

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

/-- All root-query workspaces on the actual price/outer menu share one
near-linear bound. This includes cached responses, the local signed-price
circuit, the geometric scale conversion, and the numerical tuple loop.
The constants are chosen before n, the confidence and the slot. -/
theorem tuned_original_scratch {W} {τ : ℚ} (t : TuningInput W τ) (I u l B Z Y Q O : ℕ) :
    ∃C : ℕ,∀n h,0<n→
    let a:=t.program I n scoreDen
    let Λ:=logBudget n h
    ∀j i,originalScoreRoom (a.recipes j) (installedKernel a j i).support u l n (t.capacity I n)
      Λ (Z+Λ+1) (Y*(Λ+1)) (Q*Λ) (O*(Λ+1)^2) B≤C*n*(Λ+1)^2 := by
  let V:=t.capacityFactor I+1
  let base:=t.program I 0 scoreDen
  let claim (j : Fin base.K) :=original_score_space (base.recipes j) (installedKernel base j 0).support u l B V Z Y Q O
  let fee:=fun j=>Classical.choose (claim j)
  refine ⟨univ.sup fee,?_⟩
  intro n h hn a Λ j i
  apply (Classical.choose_spec (claim j) n (t.capacity I n) Λ hn (t.capacity_linear I n hn)).trans
  gcongr
  exact le_sup (f:=fee) (mem_univ j)

end MatchingPTAS.Resources.Serial
