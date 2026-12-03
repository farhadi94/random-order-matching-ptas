import MatchingPTAS.SamplingSuffixLoad
import MatchingPTAS.SamplingOverflow

/-! # Adaptive loss through the beginning of the suffix

The deterministic summation works for any realized history. The single-interval
count estimate is a finite product of independent physical labels, to be used
conditionally at the start of each interval.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset LocalPatterns Concentration
variable {n : ℕ}

/-- Each eligible internal edge pays through its eligible endpoint in the cover. -/
theorem internal_card_le_cover (G : Finset (Edge n)) (C Z : Finset (Fin n))
    (cover : ∀ e ∈ G, e.lo ∈ Z ∨ e.hi ∈ Z) :
    ((internalEdges G C).card : ℝ) ≤ ∑ v ∈ Z ∩ C, neighborLoad G (eligible C) v := by
  classical
  let term (e : Edge n) (v : Fin n) : ℝ := if e.Incident v then eligible C (opposite e v) else 0
  have nn (e : Edge n) (v : Fin n) : 0 ≤ term e v := by dsimp [term, eligible]; split_ifs <;> norm_num
  have lower (e : Edge n) (he : e ∈ G) : (if e.lo ∈ C ∧ e.hi ∈ C then (1:ℝ) else 0) ≤ ∑ v ∈ Z ∩ C, term e v := by
    split_ifs with hc
    · obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Z ∩ C, term e v = 1 := by
        rcases cover e he with h | h
        · exact ⟨e.lo, mem_inter.mpr ⟨h,hc.1⟩, by simp [term, Edge.Incident, opposite, eligible, hc.2]⟩
        · exact ⟨e.hi, mem_inter.mpr ⟨h,hc.2⟩, by simp [term, Edge.Incident, opposite, eligible, hc.1, ne_of_gt e.lt]⟩
      rw [← hv']; exact Finset.single_le_sum (fun u _ => nn e u) hv
    · exact Finset.sum_nonneg (fun v _ => nn e v)
  have em (v : Fin n) : neighborLoad G (eligible C) v = ∑ e ∈ G, term e v := by
    rw [neighborLoad_edges]; unfold term incident; rw [Finset.sum_filter]
  have hh := Finset.sum_le_sum (s := G) lower
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm] at hh
  simpa only [em, internalEdges] using hh

/-- The eligible deficit costs a fraction of cover load, plus a single
additive concentration allowance multiplied by the sum of the stage weights. -/
theorem missing_load_budget (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (S : Finset (Edge n)) (C Z : Finset (Fin n)) (cover : ∀ i < N, ∀ e ∈ G i, e.lo ∈ Z ∨ e.hi ∈ Z)
    (α t : ℝ) (hα : 0 ≤ α)
    (missing : ∀ i < N, ((internalEdges (G i) C \ S).card : ℝ) ≤ 4*α*(internalEdges (G i) C).card+t) :
    ∑ v ∈ C, (load N G a (eligible C) v - edgeLoad S (edgeMass N G a) (eligible C) v) ≤
      8*α*(∑ v ∈ Z ∩ C, load N G a (eligible C) v) + 2*t*(∑ i ∈ range N, a i) := by
  rw [suffix_deficit_identity]
  have one (i : ℕ) (hi : i ∈ range N) : 2*a i*((internalEdges (G i) C \ S).card:ℝ) ≤
      8*α*(∑ v ∈ Z ∩ C, a i*neighborLoad (G i) (eligible C) v)+2*t*a i := by
    have hp := mul_le_mul_of_nonneg_left (missing i (mem_range.mp hi)) (show 0 ≤ 2*a i by linarith [ha i])
    have hq := mul_le_mul_of_nonneg_left (internal_card_le_cover (G i) C Z (cover i (mem_range.mp hi))) (show 0 ≤ 8*α*a i from mul_nonneg (mul_nonneg (by norm_num) hα) (ha i))
    rw [← Finset.mul_sum]; nlinarith
  apply (Finset.sum_le_sum (s := range N) one).trans_eq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; rfl

end MatchingPTAS.LoadTransfer
namespace MatchingPTAS.Sampling
open Finset Real

/-- Conditional count bound whenever the remaining independent labels each
have probability at most twice the total length of the short training prefix. -/
theorem short_interval_count {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℚ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (α : ℝ) (hr : ∀ e, (p e:ℝ) ≤ 2*α)
    (L : ℕ) (t : ℝ) (hl : 4*α*(Fintype.card E)+t ≤ L) :
    ((mean p (fun z => if L ≤ acceptedCount z then 1 else 0) : ℚ) : ℝ) ≤ exp (-t/2) := by
  apply (archive_overflow p hp L).trans; apply Real.exp_le_exp.mpr
  have hsum := Finset.sum_le_sum (s := univ) (fun e _ => hr e)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh ⊢; linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) (sub_nonneg.mpr hlog)]

end MatchingPTAS.Sampling
