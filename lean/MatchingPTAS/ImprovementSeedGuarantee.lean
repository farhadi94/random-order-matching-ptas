import MatchingPTAS.ImprovementSeedIteration

/-! # Exponential-in-rank local approximation of the bounded-degree optimum -/
noncomputable section
namespace MatchingPTAS.Improvement
variable {n : ℕ}

def boundedOpt (B : Finset (Edge n)) (w : Edge n → ℕ) : ℕ :=
  value w (exists_optimal B (value w)).choose

theorem boundedOpt_spec {B : Finset (Edge n)} (w : Edge n → ℕ) (M : Finset (Edge n))
    (hm : Feasible B M) : value w M ≤ boundedOpt B w := (exists_optimal B (value w)).choose_spec.2 M hm

/-- Manuscript form. For sufficiently large rank the error has no prefactor.
Every realization of the rule separately gives a feasible matching. -/
theorem local_seed_rank (a : ℝ) (ha : 0<a) (W d : ℕ) (hW : 0<W) :
    ∃ (L T r₀ : ℕ) (c : ℝ), 0<c ∧
    ∀ (n : ℕ) (B : Finset (Edge n)) (w : Edge n → ℕ) (r Ω : ℕ),
      (∀ v, (closedNeighborhood B v).card ≤ d+1) →
      (∀ e ∈ B, 1 ≤ w e ∧ w e ≤ W) → r₀ ≤ r → r ≤ Ω → boundedOpt B w ≤ Ω →
      (∀ zs, Feasible B (seedOutput B w L ∅ zs)) ∧
      tapeMean T (fun zs => if (value w (seedOutput B w L ∅ zs) : ℝ)+a*Ω < boundedOpt B w then 1 else 0)
        ≤ Real.exp (-c*r) := by
  obtain ⟨L,T,c,hc,rule⟩ := local_seed a ha W d hW
  obtain ⟨r₀,hr₀⟩ := exists_nat_gt (2*((T:ℝ)+1)/c)
  have hpos : 0 < r₀ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < 2*((T:ℝ)+1)/c) hr₀.le)
  refine ⟨L,T,r₀,c/2,by positivity,?_⟩
  intro n B w r Ω hd weights size rank bench
  let P := (exists_optimal B (value w)).choose
  have feasible := (exists_optimal B (value w)).choose_spec.1
  have fail := rule n B P w Ω hd feasible weights (hpos.trans_le (size.trans rank)) bench
  refine ⟨fun zs => (output_feasible_mono B w L ∅ ⟨Finset.empty_subset _,isMatching_empty⟩ zs).1,fail.trans ?_⟩
  have sr : (r₀:ℝ) ≤ r := by exact_mod_cast size
  have budget := (div_le_iff₀ hc).mp (hr₀.le.trans sr)
  have eh : (T:ℝ) ≤ Real.exp (c*r/2) := by linarith [Real.add_one_le_exp (c*r/2)]
  have b : (r:ℝ) ≤ Ω := by exact_mod_cast rank
  calc
    _ ≤ Real.exp (c*r/2) * Real.exp (-c*Ω) := mul_le_mul_of_nonneg_right eh (Real.exp_pos _).le
    _ = Real.exp (c*r/2+ -c*Ω) := (Real.exp_add ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left b hc.le])

end MatchingPTAS.Improvement
