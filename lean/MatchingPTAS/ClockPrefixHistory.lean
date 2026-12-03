import MatchingPTAS.ClockPrefixTraining

/-! Conditioning arbitrary real-valued observables of the remaining
physical clocks on a complete feasible finite prefix transcript. -/
namespace MatchingPTAS.ClockPrefix
open Finset Concentration ClockHistory
variable {m K : ℕ}

private theorem allowed_nonempty (seen : Fin m → Option (Fin (K+1))) (rest : Finset (Fin (K+1)))
    (h : rest.Nonempty) (i : Fin m) : (allowed seen rest i).Nonempty := by
  unfold allowed
  cases seen i <;> simp [h]

/-- The posterior product law applies to every observable, including rules
chosen after the fixed transcript. It also specializes to the exact
conditional cell ratios for each future query. -/
theorem posterior_observable (seen : Fin m → Option (Fin (K+1))) (rest : Finset (Fin (K+1)))
    (h : rest.Nonempty) (f : (Fin m → Fin (K+1)) → ℝ) :
    let region := Fintype.piFinset (allowed seen rest)
    (∑ z ∈ region, f z)/(region.card:ℝ) =
      productMean (fun i => PMF.uniformOfFinset (allowed seen rest i) (allowed_nonempty seen rest h i)) f := by
  classical
  let s := allowed seen rest
  let R := Fintype.piFinset s
  have atom (z : Fin m → Fin (K+1)) :
      (∏ i, ((PMF.uniformOfFinset (s i) (allowed_nonempty seen rest h i)) (z i)).toReal) =
        if z ∈ R then ((R.card:ℝ)⁻¹) else 0 := by
    by_cases hz : z ∈ R
    · have mem := Fintype.mem_piFinset.mp hz
      have each (i : Fin m) : ((PMF.uniformOfFinset (s i) (allowed_nonempty seen rest h i)) (z i)).toReal =
          ((s i).card:ℝ)⁻¹ := by rw [PMF.uniformOfFinset_apply_of_mem _ (mem i)]; simp
      simp only [if_pos hz,each,prod_inv_distrib,R,Fintype.card_piFinset,Nat.cast_prod]
    · have fail : ¬ ∀ i, z i ∈ s i := fun ok => hz (Fintype.mem_piFinset.mpr ok)
      obtain ⟨i,hi⟩ := not_forall.mp fail
      rw [if_neg hz]
      apply prod_eq_zero (mem_univ i)
      rw [PMF.uniformOfFinset_apply_of_notMem _ hi]; simp
  rw [productMean_explicit]
  change (∑ z ∈ R, f z)/(R.card:ℝ)=∑ z : Fin m → Fin (K+1),
    (∏ i, ((PMF.uniformOfFinset (s i) (allowed_nonempty seen rest h i)) (z i)).toReal)*f z
  simp_rw [atom]
  have collect (z : Fin m → Fin (K+1)) : (if z ∈ R then ((R.card:ℝ)⁻¹) else 0)*f z =
      if z ∈ R then ((R.card:ℝ)⁻¹)*f z else 0 := by split <;> simp_all
  simp_rw [collect]
  rw [sum_ite_mem,univ_inter,←mul_sum,div_eq_mul_inv,mul_comm]

end MatchingPTAS.ClockPrefix
