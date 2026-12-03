import MatchingPTAS.TrainingPrefixUnion
import MatchingPTAS.TrainingSchedule

/-! Numerical bound on the duration remaining at every adaptive stage.
The union bound applies to any stage-measurable family of candidate sets. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open ClockHistory Concentration Finset
open scoped Classical
variable (X : TrainingTest n m)

theorem futureRates_sum (l i : ℕ) :
    X.futureRates l i + (∑ j∈range i,3/(X.digits j:ℝ)) =
      ∑ j∈range (i+l),3/(X.digits j:ℝ) := by
  induction l generalizing i with
  | zero => simp [futureRates]
  | succ l ih =>
    have h := ih (i+1)
    rw [sum_range_succ] at h
    rw [show i+(l+1)=i+1+l by omega,← h,futureRates]
    ring

theorem short_future (M S : ℕ) (B ρ : ℚ) (hM : 0 < M) (base : 0 < B) (ratio : 1 < ρ)
    (N : ℕ → ℕ) (scale : ∀ i < S,(B*ρ^(S-1-i))^M≤(N i:ℚ))
    (grid : ∀ i < S,X.digits i=dyadicCutoff M (N i)) (l i : ℕ) (stop : i+l≤S) :
    X.futureRates l i ≤ 3*((2/(B:ℝ))/(1-1/(ρ:ℝ))) := by
  have total := training_fraction M S B ρ hM base ratio N scale
  have eq := X.futureRates_sum l i
  have start : 0≤∑ j∈range i,3/(X.digits j:ℝ) := sum_nonneg fun j _ => by positivity
  have subset : range (i+l)⊆range S := range_mono stop
  have cap := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j => 3/(X.digits j:ℝ)) subset (by intro j _ _;positivity)
  have costs : (∑ j∈range S,3/(X.digits j:ℝ))=3*∑ j∈range S,1/(dyadicCutoff M (N j):ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl;intro j hj
    rw [grid j (mem_range.mp hj)];ring
  rw [costs] at cap
  linarith

theorem bounded_prefix_loss (S : ℕ) (slack α : ℝ) (sel : ℕ → Cursor n → Finset (Edge n))
    (digits : ∀ i < S,0 < X.digits i) (short : ∀ i < S,X.futureRates (S-i) i≤α) (cur : Cursor n) :
    let L := fun i u => ⌈2*((sel i u ∩ u.unread.toFinset).card:ℝ)*α+slack⌉₊
    X.tapeMean S 0 (fun ω => if X.prefixDeviates sel L S 0 cur ω then 1 else 0) ≤ S*Real.exp (-slack/2) := by
  intro L
  apply X.prefix_union sel L S slack digits _ S 0 (by omega) cur
  intro i hi u A
  exact (add_le_add (mul_le_mul_of_nonneg_left (short i hi) (by positivity : 0≤2*(A.card:ℝ))) le_rfl).trans
    (Nat.le_ceil _)

end MatchingPTAS.SamplingDriver.TrainingTest
