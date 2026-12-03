import MatchingPTAS.ClockHistory
import MatchingPTAS.SamplingPatternTail
import Mathlib.Probability.Distributions.Uniform

/-! The finite rectangle description of a clock transcript gives the same
expectation as independent conditional clocks, for arbitrary stage statistics
including tests depending jointly on all remaining labels. -/
noncomputable section
namespace MatchingPTAS.ClockHistory
open Finset Concentration

theorem transcript_mean {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (A : Fin m → Finset τ) (nonempty : ∀ i, (A i).Nonempty) (f : (Fin m → τ) → ℝ) :
    (∑ z ∈ Fintype.piFinset A, f z) / (Fintype.piFinset A).card =
      productMean (fun i => PMF.uniformOfFinset (A i) (nonempty i)) f := by
  classical
  rw [productMean_explicit, Finset.sum_div]
  have atom (z : Fin m → τ) :
      (∏ i, ((PMF.uniformOfFinset (A i) (nonempty i)) (z i)).toReal) =
        if z ∈ Fintype.piFinset A then ((Fintype.piFinset A).card:ℝ)⁻¹ else 0 := by
    by_cases h : z ∈ Fintype.piFinset A
    · rw [if_pos h,Fintype.card_piFinset,Nat.cast_prod,← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp [PMF.uniformOfFinset_apply_of_mem _ ((Fintype.mem_piFinset.mp h) i)]
    · obtain ⟨i,hi⟩ : ∃ i, z i ∉ A i := by simpa using h
      rw [if_neg h]
      apply Finset.prod_eq_zero (mem_univ i)
      simp [PMF.uniformOfFinset_apply_of_notMem _ hi]
  simp_rw [atom,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro z _
  rw [div_eq_mul_inv,mul_comm]

theorem prefix_statistic {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (seen : Fin m → Option τ) (rest : Finset τ) (hr : rest.Nonempty)
    (f : (Fin m → τ) → ℝ) :
    let A := allowed seen rest
    ∃ h : ∀ i, (A i).Nonempty,
      (∑ z ∈ Fintype.piFinset A, f z) / (Fintype.piFinset A).card =
        productMean (fun i => PMF.uniformOfFinset (A i) (h i)) f := by
  intro A
  have h : ∀ i, (A i).Nonempty := Fintype.piFinset_nonempty.mp (history_possible seen hr)
  exact ⟨h,transcript_mean A h f⟩

end MatchingPTAS.ClockHistory
