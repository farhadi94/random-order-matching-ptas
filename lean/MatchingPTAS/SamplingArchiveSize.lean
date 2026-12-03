import MatchingPTAS.SamplingSuffixSize
import MatchingPTAS.SamplingOverflow

/-! # Size of the actual final suffix archive

A suffix edge charges the endpoint leaving the active set first. This includes
endpoints active at the freeze, assigned the terminal index. The theorem sums
the conditional probabilities of physical labels, so the count tail depends
on graph rank rather than the number of ambient potential labels.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset LocalPatterns Concentration
variable {n : ℕ}

def earlyOwner (exit : Fin n → ℕ) (e : Edge n) : Fin n := if exit e.lo ≤ exit e.hi then e.lo else e.hi

theorem outside_physical_mass (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (S : Finset (Edge n)) (U : Finset (Fin n)) (exit : Fin n → ℕ) (valid : ∀ v, exit v ≤ N)
    (active : ∀ e ∈ S, ∀ i < N, e ∈ G i → i ≤ exit e.lo ∧ i ≤ exit e.hi)
    (atExit : ∀ e ∈ S, e ∈ G (min (exit e.lo) (exit e.hi)))
    (D : ℕ → ℝ) (hD : ∀ i ≤ N, 0 < D i) (A : ℝ) (hA : 0 ≤ A)
    (rates : ∀ j ≤ N, ∑ i ∈ (range N).filter (fun i => i ≤ j), a i ≤ A/D j)
    (tail : ℕ → ℝ) (overscale : ∀ i ≤ N, ∑ v, (if D i < (incident (G i) v).card then ((incident (G i) v).card : ℝ) else 0) ≤ tail i) :
    ∑ e ∈ internalEdges S U, edgeMass N G a e ≤ U.card*A + ∑ i ∈ range (N+1), (A/D i)*tail i := by
  classical
  have ownerInc (e : Edge n) : e.Incident (earlyOwner exit e) := by unfold earlyOwner; split <;> simp [Edge.Incident]
  have atMin (e : Edge n) : exit (earlyOwner exit e) = min (exit e.lo) (exit e.hi) := by unfold earlyOwner; split <;> grind
  apply outside_mass_by_exit (internalEdges S U) U (N+1) (earlyOwner exit) _ exit (fun v _ => Nat.lt_succ_of_le (valid v)) _ D (fun i hi => hD i (Nat.le_of_lt_succ hi)) A hA _ (fun i v => (incident (G i) v).card) _ tail (fun i hi => overscale i (Nat.le_of_lt_succ hi))
  · intro e he; have h := (mem_filter.mp he).2; unfold earlyOwner; split <;> tauto
  · intro e he
    apply le_trans _ (rates _ (valid _)); rw [Finset.sum_filter]; unfold edgeMass
    apply Finset.sum_le_sum; intro i hi
    by_cases hm : e ∈ G i
    · have ii := active e (mem_filter.mp he).1 i (mem_range.mp hi) hm
      simp [hm, atMin, le_min ii.1 ii.2]
    · simp [hm]; split <;> simp [ha]
  · intro v _; apply Finset.card_le_card; intro e hm
    obtain ⟨he, ho⟩ := mem_filter.mp hm; apply mem_filter.mpr; rw [← ho, atMin]
    exact ⟨atExit e (mem_filter.mp he).1, ownerInc e⟩

/-- Conditional total intensity on all physical suffix labels. -/
theorem suffix_mass_budget (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (S : Finset (Edge n)) (C Z E : Finset (Fin n)) (cover : ∀ e ∈ S, e.lo ∈ Z ∨ e.hi ∈ Z)
    (x : Edge n → ℝ) (hx : ∀ e, 0 ≤ x e) (hraw : ∀ v, edgeLoad S x (eligible C) v ≤ load N G a (eligible C) v)
    (B T O : ℝ) (hB : 0 ≤ B) (cap : ∀ v ∉ E, load N G a (eligible C) v ≤ B)
    (err : ∑ v ∈ E, load N G a (eligible C) v ≤ T)
    (outside : ∑ e ∈ internalEdges S Cᶜ, x e ≤ O) :
    ∑ e ∈ S, x e ≤ ((Z ∩ C).card+Cᶜ.card)*B+2*T+O := by
  have h (U : Finset (Fin n)) : ∑ v ∈ U, edgeLoad S x (eligible C) v ≤ U.card*B+T :=
    (Finset.sum_le_sum (s := U) (fun v _ => hraw v)).trans (outside_load_cap N G a ha C U E B T hB cap err)
  linarith [mass_by_endpoints S C Z cover x hx, h (Z∩C), h Cᶜ]

end MatchingPTAS.LoadTransfer
namespace MatchingPTAS.Sampling
open Finset Real

/-- Even when every final-active edge is kept for certain, the total number
stored is controlled by that terminal graph plus the total fractional mass. -/
theorem suffix_archive_space {E : Type*} [Fintype E] [DecidableEq E]
    (S T : Finset E) (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (hz : ∀ e ∉ S, p e = 0)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (rate : ∀ e ∈ S, e ∉ T → (p e : ℝ) ≤ x e)
    (A : ℝ) (hA : ∑ e ∈ S, x e ≤ A) (L : ℕ) :
    ((mean p (fun z => if L ≤ acceptedCount z then 1 else 0) : ℚ) : ℝ) ≤ exp (A+T.card-L*log 2) := by
  classical
  have point (e : E) : (p e : ℝ) ≤ (if e ∈ S then x e else 0) + (if e ∈ T then 1 else 0) := by
    by_cases hs : e ∈ S <;> by_cases ht : e ∈ T
    · simp [hs,ht]; have h : (p e:ℝ) ≤ 1 := by exact_mod_cast (hp e).2
      linarith [hx e]
    · simp [hs,ht,rate e hs ht]
    · simp [hs,ht,hz e hs]
    · simp [hs,ht,hz e hs]
  have H := Finset.sum_le_sum (s := univ) (fun e _ => point e)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at H
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at H
  apply (archive_overflow p hp L).trans; apply Real.exp_le_exp.mpr; linarith

end MatchingPTAS.Sampling
