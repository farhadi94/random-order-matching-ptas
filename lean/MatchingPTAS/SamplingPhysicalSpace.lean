import MatchingPTAS.SamplingSummedSchedule
import MatchingPTAS.SamplingNumericalBudget

/-! # The rank-linear public size of the concrete physical suffix selector -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration
variable {n : ℕ}

def referenceSpace (Z : Finset (Fin n)) (A h : ℚ) (D : ℕ → ℚ) (r ledger : ℝ) (j : ℕ) : SpaceBudget n :=
  ⟨Z,fun i=>(⌈D i⌉₊:ℝ),fun i=>r/(degreeBound (D i):ℝ)^(2*j),
    2*(A:ℝ)/(1-1/(h:ℝ)),3,ledger⟩

theorem rounded_rates (Z : Finset (Fin n)) (A h : ℚ) (D : ℕ → ℚ) (r ledger : ℝ) (j S : ℕ)
    (ah : 0<A) (hh : 1<h) (pos : ∀ i≤S,1≤D i) (step : ∀ i<S,D i=h*D (i+1)) :
    let s := referenceSpace Z A h D r ledger j
    let w := physicalSize A (D 0) h
    (∀ i≤S,0<s.scale i) ∧ 0≤s.rateCap ∧
    ∀ i ≤ S, ∑ t ∈ (range S).filter (fun t => t ≤ i), (w t : ℝ) ≤ s.rateCap/s.scale i := by
  intro s w
  have hp : (0:ℚ)<h := zero_lt_one.trans hh
  have ar : (0:ℝ)<A := by exact_mod_cast ah
  have high : (1:ℝ)<h := by exact_mod_cast hh
  have close : 1/(h:ℝ)<1 := (div_lt_one (zero_lt_one.trans high)).mpr high
  have c₁ (i : ℕ) (hi : i≤S) : (1:ℝ)≤s.scale i := by
    change (1:ℝ)≤(⌈D i⌉₊:ℝ)
    exact_mod_cast (pos i hi).trans (Nat.le_ceil (D i))
  refine ⟨fun i hi=>zero_lt_one.trans_le (c₁ i hi),div_nonneg (by positivity) (sub_nonneg.mpr close.le),?_⟩
  intro i hi
  have d : (0:ℝ)<D i := by exact_mod_cast zero_lt_one.trans_le (pos i hi)
  have c : s.scale i≤2*(D i:ℝ) := by
    have h' := Nat.ceil_lt_add_one (zero_lt_one.trans_le (pos i hi)).le
    have e : (⌈D i⌉₊:ℚ)≤2*D i := by linarith [pos i hi]
    change (⌈D i⌉₊:ℝ)≤2*(D i:ℝ)
    exact_mod_cast e
  have identity := size_at_stage A h D S (fun t ht=>zero_lt_one.trans_le (pos t ht)) hp step i hi
  apply prefix_rates S i (fun i=>(w i:ℝ)) A (D i) (s.scale i) (1/(h:ℝ)) ar.le d
    (zero_lt_one.trans_le (c₁ i hi)) c (by positivity) close
  · intro t ht
    have x := size_relative A (D 0) h hp t i ht
    rw [identity] at x;push_cast at x; exact x
  · intro t
    change (0:ℝ)≤(physicalSize A (D 0) h t:ℝ)
    apply Rat.cast_nonneg.mpr; unfold physicalSize
    exact mul_nonneg (div_nonneg ah.le (zero_lt_one.trans_le (pos 0 (Nat.zero_le _))).le) (pow_nonneg hp.le _)

theorem concrete_intensity (S : ℕ) (a : RankBudget n) (s : SpaceBudget n) (r U J d : ℝ)
    (hr : 0≤r) (cap : s.ordinaryCap=3) (cover : (s.Z.card:ℝ)≤2*r) (out : (a.Cᶜ.card:ℝ)≤U*r)
    (rate : 0≤s.rateCap ∧ s.rateCap≤J) (ledger : s.exceptional≤r)
    (finalScale : s.scale S≤d) (one : ∀ i≤S, 1≤s.scale i)
    (nonneg : ∀ i≤S,0≤s.tail i) (sum : (∑ i∈range (S+1),s.tail i)≤r) :
    intensityBudget S a s ≤ (3*(2+U)+2+U*J+J+2*d+1)*r := by
  have Jp : 0≤J := rate.1.trans rate.2
  have weighted : (∑ i∈range (S+1),(s.rateCap/s.scale i)*s.tail i)≤J*r := by
    calc _ ≤ ∑ i∈range (S+1),J*s.tail i := by
              apply sum_le_sum; intro i hi
              have h := one i (Nat.lt_succ_iff.mp (mem_range.mp hi))
              have z : s.rateCap/s.scale i ≤ J := (div_le_iff₀ (zero_lt_one.trans_le h)).mpr (rate.2.trans (le_mul_of_one_le_right Jp h))
              exact mul_le_mul_of_nonneg_right z (nonneg i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
         _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left sum Jp
  have last : s.tail S≤r := (single_le_sum (s:=range (S+1)) (a:=S)
    (fun i hi=>nonneg i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (mem_range.mpr (Nat.lt_succ_self _))).trans sum
  exact intensity_linear S a s r U J d 1 J hr cover out cap ledger rate.1 rate.2
    (zero_le_one.trans (one S le_rfl)) finalScale (by simpa using last) weighted

end MatchingPTAS.Acquisition
