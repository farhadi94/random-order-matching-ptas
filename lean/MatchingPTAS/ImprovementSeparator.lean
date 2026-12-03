import MatchingPTAS.ImprovementGeometry
import Mathlib.Data.Finset.Card

/-! # Small pieces in a graph of degree at most two

An alternative to choosing a cyclic origin and cutting periodically:
isolate a path of `k` vertices by deleting its outside neighbors. Only
the two path endpoints can have outside neighbors, at most four in all.
If the longest remaining path is shorter, it is already a component.
-/
namespace MatchingPTAS.Improvement
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

def IsolatedIn (G : SimpleGraph V) (block active : Finset V) : Prop :=
  ∀ v ∈ block, ∀ u ∈ active, G.Adj v u → u ∈ block

theorem carve_one (G : SimpleGraph V) [Nonempty V] (k : ℕ) (hk : 0 < k)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ block cut : Finset V, block.Nonempty ∧ block.card ≤ k ∧ Disjoint block cut ∧
       k * cut.card ≤ 4 * block.card ∧ IsolatedIn G block (Finset.univ \ cut) := by
  classical
  obtain ⟨a, b, p, hp, maximum⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have size {x y : V} (q : G.Walk x y) (hq : q.IsPath) :
      q.support.toFinset.card = q.length + 1 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support]
  by_cases short : p.length + 1 ≤ k
  · refine ⟨p.support.toFinset, ∅, ⟨a, by simp⟩,
        (size p hp) ▸ short, by simp, by simp, ?_⟩
    intro x hx y _ hxy
    simp only [List.mem_toFinset] at hx ⊢
    by_cases x₁ : x = a
    · exact longest_endpoint p hp maximum (x₁ ▸ hxy)
    by_cases x₂ : x = b
    · simpa using longest_endpoint p.reverse hp.reverse (by simpa using maximum) (x₂ ▸ hxy)
    exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert
      (internal_uses_every_edge degree hp hx x₁ x₂ hxy).symm)
  · let q := p.take (k-1)
    have hq := hp.take (k-1)
    let block := q.support.toFinset
    let boundary := ((G.neighborSet a).toFinset ∪ (G.neighborSet (p.getVert (k-1))).toFinset)
    let cut := boundary \ block
    have blockSize : block.card = k := by
      rw [show block = q.support.toFinset from rfl, size q hq]
      simp only [q, Walk.take_length, inf_eq_left.mpr (by omega : k-1 ≤ p.length)]
      omega
    have cap (v : V) : (G.neighborSet v).toFinset.card ≤ 2 := by
      rw [← Set.ncard_eq_toFinset_card']; exact degree v
    have cutSize : cut.card ≤ 4 := by
      have h₁ := Finset.card_le_card (Finset.sdiff_subset : cut ⊆ boundary)
      change cut.card ≤ boundary.card at h₁
      have h₂ := Finset.card_union_le (G.neighborSet a).toFinset (G.neighborSet (p.getVert (k-1))).toFinset
      change boundary.card ≤ _ at h₂
      have := cap a
      have := cap (p.getVert (k-1))
      omega
    refine ⟨block, cut, ⟨a, by simp [block]⟩, blockSize.le,
        Finset.disjoint_sdiff, ?_, ?_⟩
    · rw [blockSize, Nat.mul_comm 4 k]
      exact Nat.mul_le_mul_left k cutSize
    · intro x hx y hy hxy
      by_contra hn
      have h₀ : y ∉ cut := (Finset.mem_sdiff.mp hy).2
      have hyb : y ∉ boundary := fun h => h₀ (Finset.mem_sdiff.mpr ⟨h, hn⟩)
      have ha : x ≠ a := by
        rintro rfl; exact hyb (Finset.mem_union_left _ (Set.mem_toFinset.mpr hxy))
      have hb : x ≠ p.getVert (k-1) := by
        rintro rfl; exact hyb (Finset.mem_union_right _ (Set.mem_toFinset.mpr hxy))
      exact hn (List.mem_toFinset.mpr (q.mem_verts_toSubgraph.mp
        (q.toSubgraph.edge_vert (internal_uses_every_edge degree hq (List.mem_toFinset.mp hx) ha hb hxy).symm)))

/-- A cut and a bounded closed piece, restricted to a given active set. -/
theorem carve_active (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ 2) (s : Finset V) (hs : s.Nonempty) :
    ∃ block cut : Finset V, block ⊆ s ∧ cut ⊆ s ∧ block.Nonempty ∧
       block.card ≤ k ∧ Disjoint block cut ∧ k * cut.card ≤ 4 * block.card ∧
       IsolatedIn G block (s \ cut) := by
  classical
  let := hs.to_subtype
  let inc : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let H := G.comap (fun v : s => v.val)
  have degH (v : s) : (H.neighborSet v).ncard ≤ 2 := by
    calc
      _ = (Subtype.val '' H.neighborSet v).ncard :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborSet v.val).ncard := Set.ncard_le_ncard (by rintro _ ⟨u,hu,rfl⟩; exact hu)
      _ ≤ 2 := degree _
  obtain ⟨b,c,bn,bc,dis,cost,closed⟩ := carve_one H k hk degH
  have subset_s (a : Finset s) : a.map inc ⊆ s := by
    intro y hy; obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hy; exact x.property
  refine ⟨b.map inc, c.map inc, subset_s _, subset_s _, bn.map, by simpa using bc,
    ?_, by simpa using cost, ?_⟩
  · exact (Finset.disjoint_map _).mpr dis
  · intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    let v : s := ⟨y, (Finset.mem_sdiff.mp hy).1⟩
    have hn : v ∉ c := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_map.mpr ⟨v,h,rfl⟩)
    exact Finset.mem_map.mpr ⟨v, closed u hu v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩) hxy,rfl⟩

/-- Delete at most a `4/k` fraction of the active vertices. Every surviving
vertex then belongs to a closed set of size at most `k`, so its entire
connected component has size at most `k`. -/
theorem small_pieces (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ 2) (s : Finset V) :
    ∃ removed ⊆ s, k * removed.card ≤ 4 * s.card ∧
      ∀ u ∈ s \ removed, ∃ b ⊆ s \ removed, u ∈ b ∧ b.card ≤ k ∧
        IsolatedIn G b (s \ removed) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨b,c,hb,hc,bn,bc,dis,cost,closed⟩ := carve_active G k hk degree s hs
    let rest := s \ (b ∪ c)
    have restSub : rest ⊆ s := Finset.sdiff_subset
    have sep : Disjoint b rest := Finset.disjoint_left.mpr
      (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 (Finset.mem_union_left _ h₁))
    have cardSum : b.card + rest.card ≤ s.card := by
      rw [← Finset.card_union_of_disjoint sep]
      exact Finset.card_le_card (Finset.union_subset hb restSub)
    have smaller : rest.card < s.card := by have := bn.card_pos; omega
    obtain ⟨c', hc', cost', ih⟩ := small_pieces G k hk degree rest
    let cut := c ∪ c'
    have cutSub : cut ⊆ s := Finset.union_subset hc (hc'.trans restSub)
    have totalCost : k * cut.card ≤ 4 * s.card := by
      calc
        _ ≤ k * (c.card + c'.card) := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = k*c.card + k*c'.card := Nat.mul_add ..
        _ ≤ 4*b.card + 4*rest.card := Nat.add_le_add cost cost'
        _ ≤ _ := by omega
    have leftover {v} (hv : v ∈ s \ cut) (hna : v ∉ b) : v ∈ rest \ c' := by
      simp only [cut, rest, Finset.mem_sdiff, Finset.mem_union, not_or] at hv ⊢
      tauto
    have oldInNew {v} (hv : v ∈ rest \ c') : v ∈ s \ cut := by
      simp only [cut, rest, Finset.mem_sdiff, Finset.mem_union, not_or] at hv ⊢
      tauto
    have inBlock {v} (hv : v ∈ b) : v ∈ s \ cut := by
      refine Finset.mem_sdiff.mpr ⟨hb hv, ?_⟩
      intro hz
      exact (Finset.mem_union.mp hz).elim
        (Finset.disjoint_left.mp dis hv) (fun h => Finset.disjoint_left.mp sep hv (hc' h))
    have active {v} (hv : v ∈ s \ cut) : v ∈ s \ c := by
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
        fun hx => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hx)⟩
    refine ⟨cut,cutSub,totalCost, ?_⟩
    intro u hu
    by_cases h : u ∈ b
    · exact ⟨b, fun _ hy => inBlock hy, h, bc, fun _ hx _ hy hxy => closed _ hx _ (active hy) hxy⟩
    · obtain ⟨old,ho,huo,hco,hiso⟩ := ih u (leftover hu h)
      refine ⟨old, fun _ hy => oldInNew (ho hy), huo, hco, ?_⟩
      intro x hx y hy hxy
      have yn : y ∉ b := by
        intro hyb
        have hxb := closed y hyb x (active (oldInNew (ho hx))) hxy.symm
        exact Finset.disjoint_left.mp sep hxb (Finset.mem_sdiff.mp (ho hx)).1
      exact hiso x hx y (leftover hy yn) hxy
  · have he : s = ∅ := by simpa using hs
    subst s
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
termination_by s.card

end MatchingPTAS.Improvement
