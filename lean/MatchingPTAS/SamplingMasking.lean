import MatchingPTAS.SamplingSuffixCapture
import MatchingPTAS.SamplingSuffixLoad

/-! # Coordinate restriction to the analysis vertex set

The algorithm hashes all original edges. For the analysis, deterministically
masking the same bits has exactly the product law with zero probability outside
the mask. This works for every event, including the induced matching rank.
-/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem mean_deterministic (t : E → Bool) (f : (E → Bool) → ℚ) :
    mean (fun e => if t e then 1 else 0) f = f t := by
  have term (e : E) (z : E → Bool) : coin (if t e then 1 else 0) (z e) = if z e = t e then 1 else 0 := by
    cases a : t e <;> cases b : z e <;> simp [coin]
  have mass (z : E → Bool) : (∏ e, coin (if t e then 1 else 0) (z e)) = if z = t then 1 else 0 := by
    simp_rw [term]; rw [Fintype.prod_boole (M₀ := ℚ) (p := fun e => z e=t e)]
    exact if_congr funext_iff.symm rfl rfl
  unfold mean; simp_rw [mass]; simp

theorem masked_law (A : Finset E) (p : E → ℚ) (f : (E → Bool) → ℚ) :
    mean p (fun z => f (fun e => z e && decide (e ∈ A))) = mean (fun e => if e ∈ A then p e else 0) f := by
  let mask (e : E) := decide (e ∈ A)
  let rate (e : E) : ℚ := if mask e then 1 else 0
  have per (z : E → Bool) : mean rate (fun y => f (fun e => z e && y e)) = f (fun e => z e && mask e) := mean_deterministic mask _
  have h := thin_mean p rate f
  simp_rw [per] at h
  have exactRate (e : E) : p e*rate e = (if e ∈ A then p e else 0) := by by_cases hh : e ∈ A <;> simp [mask,rate,hh]
  simpa only [exactRate] using h

open LoadTransfer LocalPatterns Concentration
variable {n : ℕ}

def restrictedMass (S : Finset (Edge n)) (C : Finset (Fin n)) (x : Edge n → ℚ) (e : Edge n) : ℚ :=
  if e ∈ internalEdges S C then x e else 0

/-- Restriction of the rational edge mass for Bernoulli rounding agrees exactly
with the real-valued eligible-neighbor load used during training. -/
theorem masked_vertex_load (S : Finset (Edge n)) (C : Finset (Fin n)) (x : Edge n → ℚ) (v : Fin n) :
    (vertexMass (restrictedMass S C x) v : ℝ) = if v ∈ C then edgeLoad S (fun e => (x e:ℝ)) (eligible C) v else 0 := by
  classical
  unfold vertexMass load; push_cast
  by_cases hv : v ∈ C
  · have expand (g : Edge n → ℝ) : (∑ e ∈ S, g e) = ∑ e, if e ∈ S then g e else 0 := by rw [← Finset.sum_filter]; simp
    rw [if_pos hv]; unfold edgeLoad; rw [expand]
    apply Finset.sum_congr rfl; intro e _
    by_cases hl : e.lo=v <;> by_cases hr : e.hi=v
    · exact False.elim (ne_of_lt e.lt (hl.trans hr.symm))
    · subst v; by_cases hi : e.hi ∈ C <;> by_cases hs : e ∈ S <;> simp [restrictedMass,internalEdges, Sampling.incident,Edge.Incident,opposite,eligible,hi,hv,hs]
    · subst v; by_cases lo : e.lo ∈ C <;> by_cases hs : e ∈ S <;> simp [restrictedMass,internalEdges, Sampling.incident,Edge.Incident,opposite,eligible,lo,hv,hs,ne_of_gt e.lt]
    · simp [Sampling.incident, Edge.Incident, hl, hr, Ne.symm hl, Ne.symm hr]
  · rw [if_neg hv]; apply Finset.sum_eq_zero; intro e _
    by_cases hl : e.lo=v <;> by_cases hr : e.hi=v
    · exact False.elim (ne_of_lt e.lt (hl.trans hr.symm))
    · subst v; simp [Sampling.incident,restrictedMass,internalEdges,hv]
    · subst v; simp [Sampling.incident,restrictedMass,internalEdges,hv]
    · simp [Sampling.incident,hl,hr]

end MatchingPTAS.Sampling
