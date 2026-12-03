import MatchingPTAS.SamplingDyadicScale
import MatchingPTAS.CensoredNeighborhoods
import MatchingPTAS.SamplingCrop
import MatchingPTAS.PatternTruncation

/-! The total weight of vertices at which cropping either physical graph can
alter a sampled estimate. All bounds hold simultaneously for every sample
used within the stage. -/
namespace MatchingPTAS.Concentration
open Finset LocalPatterns EndpointSample

noncomputable def highVertices (H : Finset (Edge n)) (D : ℕ) :=
  univ.filter (fun v => D < (incident H v).card)

theorem crop_eq_trim (H : Finset (Edge n)) (D : ℕ) : crop H (highVertices H D) = trim H D := by
  classical
  ext e
  simp [crop,highVertices,trim]

theorem affected_high_count (e : Fin m → Edge n) (z : Fin m → Bool) (R D b : ℕ) :
    let H := remaining e z
    (affectedRoots H (highVertices H D) R).card * D^b ≤
      ∑ v ∈ active e z, (1+2*(incidentLabels e v).card)^(R+b) := by
  classical
  intro H
  have eq : affectedRoots H (highVertices H D) R = univ.filter (fun v => ∃ w ∈ ball H v R, D < (incident H w).card) := by
    ext v
    simp [affectedRoots,Finset.not_disjoint_iff,highVertices]
  rw [eq]
  exact bad_neighborhoods _ _ _ _ _

/-- A single surviving reference-degree moment controls every dyadic stage of
the run. The heavy candidate term is charged to actual incident edges. -/
theorem crop_budget (edge : Fin m → Edge n) (z : Fin m → Bool) (J : Finset (Edge n)) (R M N j : ℕ)
    (hM : 0<M) (hN : 0<N) (Y : Finset (Fin n))
    (capped : ∀ v, (neighbors (crop J Y) v).card ≤ N) :
    let H := remaining edge z
    let t := dyadicCutoff M N
    let X := highVertices H t
    let sumMoment := ∑ v ∈ active edge z, (1+2*(incidentLabels edge v).card)^(R+M*(j+1))
    (cropExceptions H J X Y R).card*N^j ≤
      2*(∑ v ∈ Y, (incident J v).card)*N^j + 2^(M*(j+1))*sumMoment := by
  intro H t X sumMoment
  let B := affectedRoots H X R
  have c := cropExceptions_card H J X Y R N capped
  have inc : ∑ v ∈ Y, (neighbors J v).card ≤ 2*∑ v ∈ Y, (incident J v).card := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun w _ => neighbors_card_le_twice_incident J w)
  have cc := affected_high_count edge z R t (M*(j+1))
  have grid : N ≤ (2*t)^M := (dyadic_bracket hM hN).2.le
  have per : B.card*N^(j+1) ≤ 2^(M*(j+1))*sumMoment := by
    calc
      _ ≤ B.card*((2*t)^M)^(j+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grid _)
      _ = 2^(M*(j+1))*(B.card*t^(M*(j+1))) := by rw [← pow_mul,mul_pow];ring
      _ ≤ _ := Nat.mul_le_mul_left _ cc
  calc
    _ ≤ ((2*∑ v ∈ Y, (incident J v).card)+B.card*N)*N^j :=
      Nat.mul_le_mul_right _ (c.trans (Nat.add_le_add_right inc _))
    _ ≤ _ := by rw [add_mul]; apply Nat.add_le_add_left; simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using per

/-- If a set has small cardinality and the weights have bounded quadratic
deviation from one, its weight is small. This form is convenient for integer
degree thresholds and requires no division. -/
theorem exceptional_weight (S : Finset (Fin n)) (w : Fin n → ℝ) (t : ℝ) (_ht : 0<t) :
    2*t*(∑ v ∈ S, w v) ≤ (2*t+1)*S.card + t^2*∑ v, (w v-1)^2 := by
  have pt (v : Fin n) : 2*t*w v ≤ (2*t+1) + t^2*(w v-1)^2 := by
    nlinarith only [sq_nonneg (t*(w v-1)-1)]
  have total := Finset.sum_le_sum (s:=S) (fun v _ => pt v)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at total
  have sup := Finset.sum_le_univ_sum_of_nonneg (s:=S) (fun v => sq_nonneg (w v-1))
  linarith only [total,mul_le_mul_of_nonneg_left sup (sq_nonneg t)]

end MatchingPTAS.Concentration
