import MatchingPTAS.SamplingGroupedCoins

/-! # From the suffix load estimates to an actual archived matching

A comparison endpoint can have small load, and some vertices can have excessive
load. The two positive-part budgets pay these defects separately before rounding
the physical retained graph.
-/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset
variable {n : ℕ}

def vertexMass (x : Edge n → ℚ) (v : Fin n) : ℚ := load Edge.lo Edge.hi x v

def clippedMass (x : Edge n → ℚ) (e : Edge n) : ℚ :=
  if vertexMass x e.lo ≤ 2 ∧ vertexMass x e.hi ≤ 2 then x e else 0

private theorem vertexMass_nonneg (x : Edge n → ℚ) (hx : ∀ e, 0 ≤ x e) (v : Fin n) : 0 ≤ vertexMass x v :=
  Finset.sum_nonneg (fun e _ => by split <;> grind)

/-- Every physical edge contributes its weight at exactly two distinct endpoints. -/
theorem total_vertex_mass (x : Edge n → ℚ) : ∑ v, vertexMass x v = 2*∑ e, x e := by
  classical
  unfold vertexMass load; rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
  have step (v : Fin n) : (if incident Edge.lo Edge.hi v e then x e else 0) =
      (if e.lo=v then x e else 0) + (if e.hi=v then x e else 0) := by
    by_cases l : e.lo=v <;> by_cases r : e.hi=v
    · exact False.elim (ne_of_lt e.lt (l.trans r.symm))
    all_goals simp only [incident, l, r, false_or, or_false, if_pos, if_neg, add_zero, zero_add, not_false_eq_true]
  simp_rw [step]; rw [Finset.sum_add_distrib]; simp; ring

theorem clipped_feasible (x : Edge n → ℚ) (hx : ∀ e, 0 ≤ x e) (v : Fin n) : vertexMass (clippedMass x) v ≤ 2 := by
  classical
  by_cases hv : vertexMass x v ≤ 2
  · apply le_trans _ hv; apply Finset.sum_le_sum; intro e _
    unfold clippedMass; split_ifs <;> grind
  · have hz : vertexMass (clippedMass x) v = 0 := by
      apply Finset.sum_eq_zero; intro e _
      by_cases h : incident Edge.lo Edge.hi v e
      · rw [if_pos h]; unfold clippedMass
        rcases h with h | h <;> simp [h, hv]
      · exact if_neg h
    rw [hz]; norm_num

/-- Every dropped edge is paid at one or both overloaded endpoints. -/
private theorem trim_loss (x : Edge n → ℚ) (hx : ∀ e, 0 ≤ x e) :
    ∑ e, (x e-clippedMass x e) ≤ ∑ v, if 2 < vertexMass x v then vertexMass x v else 0 := by
  classical
  let B := univ.filter (fun v => 2 < vertexMass x v)
  have hit (e : Edge n) : x e-clippedMass x e ≤ ∑ v ∈ B, (if incident Edge.lo Edge.hi v e then x e else 0) := by
    have nn (v : Fin n) : 0 ≤ (if incident Edge.lo Edge.hi v e then x e else 0) := by split <;> grind
    by_cases h : vertexMass x e.lo ≤ 2 ∧ vertexMass x e.hi ≤ 2
    · simp only [clippedMass, if_pos h, sub_self]; exact Finset.sum_nonneg fun v _ => nn v
    · simp only [clippedMass, if_neg h, sub_zero]; push Not at h
      obtain ⟨v, hv, hi⟩ : ∃ v ∈ B, incident Edge.lo Edge.hi v e := by
        by_cases hl : vertexMass x e.lo ≤ 2
        · exact ⟨e.hi, mem_filter.mpr ⟨mem_univ _, h hl⟩, Or.inr rfl⟩
        · exact ⟨e.lo, mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hl⟩, Or.inl rfl⟩
      simpa only [if_pos hi] using Finset.single_le_sum (s := B) (a := v) (f := fun u => if incident Edge.lo Edge.hi u e then x e else 0) (fun u _ => nn u) hv
  have h := Finset.sum_le_sum (s := univ) (fun e _ => hit e)
  rw [Finset.sum_comm] at h; rw [← Finset.sum_filter]; exact h

/-- The endpoint deficits give `|Q|−B−8A` units of doubled feasible mass. -/
theorem clipped_supply (x : Edge n → ℚ) (hx : ∀ e, 0 ≤ x e) (Q : Finset (Fin n))
    (a A B : ℚ) (ha : a ≤ 3/2) (hExcess : ∑ v, max (vertexMass x v-a) 0 ≤ A)
    (under : ∑ v ∈ Q, max (1-vertexMass x v) 0 ≤ B) :
    Q.card-(B+8*A) ≤ 2*∑ e, clippedMass x e := by
  have ho (v : Fin n) : (if 2 < vertexMass x v then vertexMass x v else 0) ≤ 4*max (vertexMass x v-a) 0 := by
    split_ifs <;> linarith [le_max_left (vertexMass x v-a) 0, le_max_right (vertexMass x v-a) 0]
  have htrim := (trim_loss x hx).trans (Finset.sum_le_sum (s := univ) (fun v _ => ho v))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at htrim
  have lo (v : Fin n) : (1:ℚ) ≤ vertexMass x v + max (1-vertexMass x v) 0 := by linarith [le_max_left (1-vertexMass x v) 0]
  have hs := Finset.sum_le_sum (s := Q) (fun v _ => lo v)
  rw [Finset.sum_add_distrib] at hs; simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hh : (∑ v ∈ Q, vertexMass x v) ≤ 2*∑ e, x e := (Finset.sum_le_univ_sum_of_nonneg (vertexMass_nonneg x hx)).trans_eq (total_vertex_mass x)
  linarith

/-- Final suffix rounding from the two physical load budgets. `M` is the certain
matching; `Q` are distinct endpoints of the other surviving comparison edges. -/
theorem suffix_capture_from_loads {k : ℕ} (S : Finset (Edge n)) (owner : Edge n → Fin k) (cover : Fin k → Fin n)
    (hcover : ∀ e ∈ S, e.Incident (cover (owner e))) (p x : Edge n → ℚ) (hx : ∀ e, 0 ≤ x e)
    (hp : ∀ e, min 1 (x e) ≤ p e ∧ p e ≤ 1) (hz : ∀ e ∉ S, p e = 0)
    (M : Finset (Edge n)) (hM : IsMatching M) (hc : ∀ e ∈ M, p e = 1) (Q : Finset (Fin n))
    (a A B : ℚ) (ha : a ≤ 3/2) (hExcess : ∑ v, max (vertexMass x v-a) 0 ≤ A)
    (under : ∑ v ∈ Q, max (1-vertexMass x v) 0 ≤ B) (hk : 0 < k) (u : ℚ) (hu : 0 ≤ u) :
    ((mean p (fun z => if archiveRank z ≤ (M.card+Q.card-(B+8*A))/33-u then 1 else 0) : ℚ) : ℝ) ≤
      Real.exp (-2*(u:ℝ)^2/k) := by
  have hclip (e : Edge n) : 0 ≤ clippedMass x e := by unfold clippedMass; split <;> grind
  have hprob (e : Edge n) : clippedMass x e/8 ≤ p e ∧ p e ≤ 1 := by
    refine ⟨?_, (hp e).2⟩
    apply le_trans _ (hp e).1; apply le_min
    · have hv : clippedMass x e ≤ vertexMass (clippedMass x) e.lo := le_own_load Edge.lo Edge.hi (clippedMass x) hclip e
      linarith [clipped_feasible x hx e.lo]
    · unfold clippedMass; split <;> linarith [hx e]
  exact Concentration.suffix_rank_capture S owner cover hcover p (clippedMass x) hclip (clipped_feasible x hx) hprob hz M hM hc Q.card (B+8*A) (clipped_supply x hx Q a A B ha hExcess under) hk u hu

end MatchingPTAS.Sampling
