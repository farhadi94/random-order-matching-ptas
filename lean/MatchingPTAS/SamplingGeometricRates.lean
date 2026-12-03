import MatchingPTAS.SamplingCompleteLedger
import MatchingPTAS.SamplingDyadicScale

/-! # Uniform cumulative budgets on the rounded physical degree schedule

Any positive integer error exponent suffices for summability. Using its
first power loses only a constant and makes the dependence on the last
scale explicit.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration

/-- The unrounded scale has exact geometric growth in reverse time; both
integer scales used by the estimator can be bounded without an approximation
to a real exponent. -/
theorem scale_envelopes (S i M j N : ℕ) (B ρ D : ℚ)
    (Bpos : 1≤B) (ratio : 1<ρ) (power : 0<M) (exp : 0<j)
    (formula : D=(B*ρ^(S-1-i))^M) (lower : D≤(N:ℚ)) (upper : (N:ℚ)≤4*D) :
    1≤(D:ℝ) ∧ 1/((N:ℝ)^j) ≤ (1/(B:ℝ))*(1/(ρ:ℝ))^(S-1-i) ∧
    (N:ℝ)/((D:ℝ)*dyadicCutoff M N) ≤ (8/(B:ℝ))*(1/(ρ:ℝ))^(S-1-i) := by
  let k := S-1-i
  let y := B*ρ^k
  have one : (1:ℚ)≤y := one_le_mul_of_one_le_of_one_le Bpos (one_le_pow₀ ratio.le)
  have yD : y≤D := by rw [formula]; change y≤y^M; simpa only [pow_one] using pow_le_pow_right₀ one power
  have Dpos : (0:ℚ)<D := zero_lt_one.trans_le (one.trans yD)
  have Np : 0<N := by exact_mod_cast Dpos.trans_le lower
  have np : (1:ℝ)≤N := by exact_mod_cast Np
  have nj : (N:ℝ)≤(N:ℝ)^j := by simpa only [pow_one] using pow_le_pow_right₀ np exp
  have yr : (0:ℝ)<y := by exact_mod_cast zero_lt_one.trans_le one
  have yn : (y:ℝ)≤(N:ℝ)^j := (show (y:ℝ)≤(N:ℝ) by exact_mod_cast yD.trans lower).trans nj
  have ident : (1/(B:ℝ))*(1/(ρ:ℝ))^k = 1/(y:ℝ) := by dsimp [y]; push_cast; rw [div_pow,one_pow,div_mul_div_comm,one_mul]
  have bref := (dyadic_bracket power Np).2
  have small : y < 2*(dyadicCutoff M N:ℚ) := by
    by_contra! opposite
    have wrong := pow_le_pow_left₀ (by positivity : (0:ℚ)≤2*dyadicCutoff M N) opposite M
    have bn : (N:ℚ)<(2*(dyadicCutoff M N:ℚ))^M := by exact_mod_cast bref
    exact (not_lt_of_ge (wrong.trans (by change (B*ρ^(S-1-i))^M≤(N:ℚ); exact formula ▸ lower))) bn
  have sr : (y:ℝ) ≤ 2*(dyadicCutoff M N:ℝ) := by exact_mod_cast small.le
  have d : (0:ℝ)<D := by exact_mod_cast Dpos
  have t : (0:ℝ)<dyadicCutoff M N := by unfold dyadicCutoff; positivity
  refine ⟨by exact_mod_cast one.trans yD,?_,?_⟩
  · change 1/(N:ℝ)^j ≤ (1/(B:ℝ))*(1/(ρ:ℝ))^k
    rw [ident]; exact one_div_le_one_div_of_le yr yn
  · have identity : (8/(B:ℝ))*(1/(ρ:ℝ))^k = 8/(y:ℝ) := by
      calc _ = 8*((1/(B:ℝ))*(1/(ρ:ℝ))^k) := by ring
           _ = _ := by rw [ident]; ring
    rw [identity,div_le_div_iff₀ (mul_pos d t) yr]
    have up : (N:ℝ) ≤ 4*(D:ℝ) := by exact_mod_cast upper
    nlinarith only [mul_le_mul_of_nonneg_right up yr.le,mul_le_mul_of_nonneg_left sr d.le]

/-- Once the terminal scale is at least B, all first-failure mass, low-degree
cardinality and score tolerances are summably small independently of S. -/
theorem cumulative_envelopes (S : ℕ) (a D tol cost tail low : ℕ → ℝ)
    (B A H r x : ℝ) (hB : 0<B) (hA : 0≤A) (hH : 0≤H) (hr : 0≤r) (hx : 0≤x) (hx' : x<1)
    (size : ∀ i<S,0≤a i*D i ∧ a i*D i≤2*A)
    (T : ∀ i<S,tol i≤(8/B)*x^(S-1-i))
    (C : ∀ i<S,cost i≤(H*r/B)*x^(S-1-i))
    (U : ∀ i<S,a i*tail i≤(A*r/B)*x^(S-1-i))
    (L : ∀ i<S,low i≤(r/B)*x^(S-1-i))
    (cap : ℝ) (hn : 0≤cap) :
    prefixLoad tol S ≤ 8/(B*(1-x)) ∧
    (∑ i∈range S, cost i*(1+cap+tailAllowance a D S i))+(∑ i∈range S,a i*tail i)
      ≤ (r/B)*(H*((1+cap+2*A)/(1-x)+2*A*x/(1-x)^2)+A/(1-x)) ∧
    (∑ i∈range S, low i) ≤ r/(B*(1-x)) := by
  have h₁ := decreasing_error_sum S tol (8/B) x (by positivity) hx hx' T
  have h₂ := geometric_first_failure_budget S a D cost tail cap (2*A) (H*r/B) (A*r/B) x x hn (by positivity)
    (by positivity) (by positivity) hx hx' hx hx' size C U
  have h₃ := decreasing_error_sum S low (r/B) x (by positivity) hx hx' L
  refine ⟨h₁.trans_eq (div_div _ _ _),h₂.trans_eq (by ring),h₃.trans_eq (div_div _ _ _)⟩

/-- One cutoff works for every rank and every graph size. Growth of B is
unrestricted after the estimator and its tail constants have been chosen. -/
theorem terminal_cutoff {η : ℝ} (positive : 0<η) (floor E : ℝ) :
    ∃ B : ℕ, floor≤B ∧ 1≤B ∧ ∀ b : ℝ, (B:ℝ)≤b → E/b ≤ η := by
  let B := max 1 ⌈max floor (E/η)⌉₊
  have floor' : floor≤(B:ℝ) := (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈max floor (E/η)⌉₊))
  have large : E/η≤(B:ℝ) := (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈max floor (E/η)⌉₊))
  refine ⟨B,floor',le_max_left _ _,fun b hb => ?_⟩
  have b1 : (1:ℝ)≤B := by exact_mod_cast le_max_left 1 ⌈max floor (E/η)⌉₊
  exact (div_le_iff₀ (zero_lt_one.trans_le (b1.trans hb))).mpr (by linarith only [(div_le_iff₀ positive).mp (large.trans hb),mul_comm η b])

/-- Partial sums of the geometric stage weights bound the rate used by the
suffix hash at each possible last active index, including the always-retained
terminal graph. -/
theorem prefix_rates (S j : ℕ) (a : ℕ → ℝ) (A D c x : ℝ) (hA : 0≤A) (hD : 0<D)
    (cpos : 0<c) (ceilBound : c≤2*D) (hx : 0≤x) (hx' : x<1)
    (rate : ∀ i≤j, a i=(A/D)*x^(j-i)) (nonnegative : ∀ i,0≤a i) :
    ∑ i∈(range S).filter (fun i => i≤j), a i ≤ (2*A/(1-x))/c := by
  have sub : (range S).filter (fun i => i≤j) ⊆ range (j+1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  have bound := decreasing_error_sum (j+1) a (A/D) x (by positivity) hx hx'
    (by intro i hi; simpa using (rate i (Nat.lt_succ_iff.mp hi)).le)
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nonnegative i)).trans
  apply bound.trans
  have d : 0<1-x := by linarith
  rw [div_div,div_div,div_le_div_iff₀ (mul_pos hD d) (mul_pos d cpos)]
  nlinarith only [mul_le_mul_of_nonneg_left ceilBound (mul_nonneg hA d.le)]

end MatchingPTAS.Acquisition
