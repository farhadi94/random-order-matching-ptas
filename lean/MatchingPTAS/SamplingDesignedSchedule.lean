import MatchingPTAS.SamplingDesign

/-! Every deterministic schedule hypothesis for the physical array updates. -/
noncomputable section
namespace MatchingPTAS.Acquisition.Design
open Finset LoadTransfer SamplingDriver Concentration EndpointSample
open scoped Classical

def unscaled (g : Design) (n i : ℕ) : ℚ := (g.level n i:ℚ)/(g.A*dyadicCutoff g.par.exponent (g.level n i))
def εstep (g : Design) (n i : ℕ) : ℝ := (g.size n i:ℝ)*(g.unscaled n i:ℝ)
def loss (g : Design) (n : ℕ) (r : ℝ) (i : ℕ) := r/(g.level n i:ℝ)^1
def costs (g : Design) (n : ℕ) (r : ℝ) (i : ℕ) := g.par.outlierBound*r/(g.level n i:ℝ)^1
def high (g : Design) (n : ℕ) (r : ℝ) (i : ℕ) := r/(g.level n i:ℝ)^(2*1)
def rounded (g : Design) (n i : ℕ) := (⌈g.degree n i⌉₊:ℝ)
def weightReal (g : Design) (n i : ℕ) := (g.size n i:ℝ)

structure ActualBounds (g : Design) (n : ℕ) (r κ : ℝ) : Prop where
  tolerance : prefixLoad (g.εstep n) (g.stages n)≤κ
  ledger : (∑ i∈range (g.stages n),g.costs n r i*(1+3+tailAllowance (g.weightReal n) (g.rounded n) (g.stages n) i))+
    (∑ i∈range (g.stages n),g.weightReal n i*g.high n r i)≤κ*r/2
  low : (∑ i∈range (g.stages n),g.loss n r i)≤κ*r/2
  mass : prefixLoad (g.weightReal n) (g.stages n)≤1
  tails : (∑ i∈range (g.stages n+1),g.high n r i)≤κ*r/2
  time : (∑ i∈range (g.stages n+1),1/(dyadicCutoff g.par.exponent (g.level n i):ℝ))≤κ/384

theorem bounds (g : Design) (n : ℕ) (r : ℝ) (κ : ℚ) (B : 1≤g.B) (rho : 1<g.rho)
    (M : 0<g.par.exponent) (ratio : 1<g.ratio) (hr : 0≤r) (nums : g.numerical κ) :
    ActualBounds g n r κ := by
  let S := g.stages n
  let D := g.degree n
  let a i := (g.A:ℝ)/(D i:ℝ)
  have geo := g.geometry n B rho M
  have atStep (i : ℕ) (hi : i≤S) : g.weightReal n i=a i := by
    have eq := size_at_stage g.A g.ratio D S (fun j _=>zero_lt_one.trans_le (geo.1 j)) (zero_lt_one.trans ratio) geo.2.1 i hi
    change (physicalSize g.A (D 0) g.ratio i:ℝ)=(g.A:ℝ)/(D i:ℝ)
    rw [eq,Rat.cast_div]
  have tt (i : ℕ) (hi : i<S) : g.εstep n i = a i*((g.level n i:ℝ)/((g.A:ℝ)*dyadicCutoff g.par.exponent (g.level n i))) := by
    change g.weightReal n i*(g.unscaled n i:ℝ)=_
    rw [atStep i hi.le];unfold unscaled;push_cast;rfl
  have ta (i : ℕ) : tailAllowance (g.weightReal n) (g.rounded n) S i=tailAllowance a (g.rounded n) S i := by
    apply sum_congr rfl;intro j hj;rw [atStep j (mem_range.mp hj).le]
  obtain ⟨tol,paid,low,mass,tails,time⟩ := nums n r hr
  refine ⟨?_,?_,low,?_,tails,time⟩
  · apply Eq.trans_le _ tol
    unfold prefixLoad;apply sum_congr rfl; intro i hi;exact tt i (mem_range.mp hi)
  · apply Eq.trans_le _ paid
    congr 1
    · apply sum_congr rfl;intro i _;rw [ta i];rfl
    · apply sum_congr rfl;intro i hi;rw [atStep i (mem_range.mp hi).le];rfl
  · apply Eq.trans_le _ mass
    apply sum_congr rfl;intro i hi;exact atStep i (mem_range.mp hi).le

theorem short_clock (g : Design) {n m : ℕ} (X : TrainingTest n m) (κ : ℚ)
    (grid : ∀ i,X.digits i=dyadicCutoff g.par.exponent (g.level n i))
    (time : (∑ i∈range (g.stages n+1),1/(dyadicCutoff g.par.exponent (g.level n i):ℝ))≤(κ:ℝ)/384)
    (i : ℕ) (hi : i<g.stages n) : X.futureRates (g.stages n-i) i ≤ (κ:ℝ)/128 := by
  have telescope := X.futureRates_sum (g.stages n-i) i
  rw [Nat.add_sub_of_le hi.le] at telescope
  have prefixNonneg : 0 ≤ ∑ j∈range i, 3/(X.digits j:ℝ) := sum_nonneg (fun _ _=>by positivity)
  have inc := sum_le_sum_of_subset_of_nonneg (s:=range (g.stages n)) (t:=range (g.stages n+1))
    (f:=fun j=>1/(dyadicCutoff g.par.exponent (g.level n j):ℝ)) (range_mono (Nat.le_succ _)) (fun j _ _=>by positivity)
  have eq : (∑ j∈range (g.stages n),3/(X.digits j:ℝ))=3*∑ j∈range (g.stages n),1/(dyadicCutoff g.par.exponent (g.level n j):ℝ) := by
    rw [mul_sum];apply sum_congr rfl;intro j _;rw [grid];ring
  rw [eq] at telescope;linarith

end MatchingPTAS.Acquisition.Design
