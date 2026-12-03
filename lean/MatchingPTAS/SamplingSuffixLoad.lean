import MatchingPTAS.SamplingLoadTransfer
import MatchingPTAS.SamplingPatternGeometry

/-! # Restricting the accumulated physical load to a common suffix

Surviving labels have mass equal to the sum of their active stage weights. The
load loss, summed on eligible vertices, counts each missing eligible-to-eligible
physical label exactly twice, multiplied by the weights of its active stages.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset LocalPatterns Concentration
variable {n : ℕ}

local instance (e : Edge n) (v : Fin n) : Decidable (e.Incident v) := Classical.propDecidable _

def edgeMass (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (e : Edge n) : ℝ :=
  ∑ i ∈ range N, if e ∈ G i then a i else 0

def edgeLoad (S : Finset (Edge n)) (x : Edge n → ℝ) (h : Fin n → ℝ) (v : Fin n) : ℝ := by
  classical exact ∑ e ∈ S, if e.Incident v then x e*h (opposite e v) else 0

private theorem image_opp (G : Finset (Edge n)) (v : Fin n) :
    (incident G v).image (fun e => opposite e v) = univ.filter (adjacent G v) := by
  classical
  ext w; constructor
  · intro hw; obtain ⟨e, he, rfl⟩ := mem_image.mp hw; obtain ⟨hG, hv⟩ := mem_filter.mp he
    apply mem_filter.mpr; refine ⟨mem_univ _, e, hG, ?_⟩
    rcases hv with h | h
    · exact Or.inl ⟨h.symm, by simp [opposite, h]⟩
    · exact Or.inr ⟨by simp only [opposite, if_neg (show v ≠ e.lo from h ▸ ne_of_gt e.lt)], h.symm⟩
  · intro hw; obtain ⟨e, he, h | h⟩ := (mem_filter.mp hw).2
    · exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, Or.inl h.1.symm⟩, by simpa only [opposite, if_pos h.1.symm] using h.2⟩
    · have hn : v ≠ e.lo := h.2.symm ▸ ne_of_gt e.lt
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, Or.inr h.2.symm⟩, by simpa only [opposite, if_neg hn] using h.1⟩

theorem neighborLoad_edges (G : Finset (Edge n)) (v : Fin n) (h : Fin n → ℝ) :
    neighborLoad G h v = ∑ e ∈ incident G v, h (opposite e v) := by
  classical
  unfold neighborLoad; rw [← Finset.sum_filter, ← image_opp, Finset.sum_image (opposite_injective G v)]

/-- The suffix's vertex load computed from accepted mass uses the same physical
coordinates as the cumulative degree estimator. -/
theorem restriction_load (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ)
    (S : Finset (Edge n)) (h : Fin n → ℝ) (v : Fin n) :
    edgeLoad S (edgeMass N G a) h v = load N (fun i => G i ∩ S) a h v := by
  classical
  let val (e : Edge n) := if e.Incident v then h (opposite e v) else 0
  have per (e : Edge n) : (if e.Incident v then edgeMass N G a e*h (opposite e v) else 0) =
      ∑ i ∈ range N, if e ∈ G i then a i*val e else 0 := by
    by_cases hinc : e.Incident v
    · rw [if_pos hinc, edgeMass, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; by_cases hE : e ∈ G i <;> simp [hE, hinc, val]
    · simp [hinc, val]
  unfold edgeLoad load; simp_rw [per]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, ← Finset.mul_sum]; congr 1
  rw [neighborLoad_edges, Finset.inter_comm (G i) S]; unfold val; rw [← Finset.sum_filter]; rfl

/-- Both endpoints are eligible. -/
def internalEdges (S : Finset (Edge n)) (C : Finset (Fin n)) := S.filter (fun e => e.lo ∈ C ∧ e.hi ∈ C)

private theorem endpoint_sum (C : Finset (Fin n)) (e : Edge n) :
    (∑ v ∈ C, (if e.Incident v then eligible C (opposite e v) else 0)) =
      (if e.lo ∈ C ∧ e.hi ∈ C then (2:ℝ) else 0) := by
  classical
  have term (v : Fin n) : (if e.Incident v then eligible C (opposite e v) else 0) =
      (if v=e.lo then eligible C e.hi else 0) + (if v=e.hi then eligible C e.lo else 0) := by
    by_cases hl : v=e.lo <;> by_cases hr : v=e.hi
    · exact False.elim (ne_of_lt e.lt (hl.symm.trans hr))
    all_goals simp [Edge.Incident, opposite, hl, hr, ne_of_lt e.lt, ne_of_gt e.lt]
  simp_rw [term]; rw [Finset.sum_add_distrib]; by_cases hl : e.lo ∈ C <;> by_cases hr : e.hi ∈ C <;> simp [eligible, hl, hr]
  all_goals norm_num

/-- Exact double counting of internal edges, with arbitrary physical edge masses. -/
theorem total_internal_edge_load (S : Finset (Edge n)) (x : Edge n → ℝ) (C : Finset (Fin n)) :
    ∑ v ∈ C, edgeLoad S x (eligible C) v = 2*∑ e ∈ internalEdges S C, x e := by
  classical
  unfold edgeLoad; rw [Finset.sum_comm, Finset.mul_sum]; unfold internalEdges; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro e _
  calc
    _ = ∑ v ∈ C, x e*(if e.Incident v then eligible C (opposite e v) else 0) := by
      apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp_all
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [endpoint_sum]; split_ifs <;> ring

/-- Lost load is exactly twice the charge of missing internal edges at each stage. -/
theorem suffix_deficit_identity (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (S : Finset (Edge n)) (C : Finset (Fin n)) :
    ∑ v ∈ C, (load N G a (eligible C) v - edgeLoad S (edgeMass N G a) (eligible C) v) =
      ∑ i ∈ range N, 2*a i*((internalEdges (G i) C \ S).card:ℝ) := by
  classical
  have hd (T : Finset (Edge n)) : (∑ v ∈ C, neighborLoad T (eligible C) v) = 2*(internalEdges T C).card := by
    have one (v : Fin n) : edgeLoad T (fun _ => 1) (eligible C) v = neighborLoad T (eligible C) v := by
      rw [neighborLoad_edges]; unfold edgeLoad; simp only [one_mul, ← Finset.sum_filter]; rfl
    have hh := total_internal_edge_load T (fun _ => 1) C; simpa only [one, Finset.sum_const, nsmul_eq_mul, mul_one] using hh
  simp_rw [restriction_load]; unfold load; simp_rw [← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  simp_rw [← mul_sub]; rw [← Finset.mul_sum, Finset.sum_sub_distrib, hd, hd]
  have eq : internalEdges (G i ∩ S) C = internalEdges (G i) C ∩ S := by ext e; simp [internalEdges]; tauto
  rw [eq]; have hn := Finset.card_sdiff_add_card_inter (internalEdges (G i) C) S
  have hnr : ((internalEdges (G i) C \ S).card:ℝ) + ((internalEdges (G i) C ∩ S).card:ℝ) = (internalEdges (G i) C).card := by exact_mod_cast hn
  nlinarith [congrArg (fun y : ℝ => 2*a i*y) hnr]

theorem suffix_load_le (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (S : Finset (Edge n))
    (C : Finset (Fin n)) (v : Fin n) : edgeLoad S (edgeMass N G a) (eligible C) v ≤ load N G a (eligible C) v := by
  rw [restriction_load]; apply Finset.sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (ha i); apply neighborLoad_antitone (Finset.inter_subset_left) _ _ v
  intro w; unfold eligible; split <;> norm_num

end MatchingPTAS.LoadTransfer
