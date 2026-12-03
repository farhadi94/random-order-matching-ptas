import MatchingPTAS.ImprovementQuantitative
import MatchingPTAS.ImprovementParity

/-! # The precise path or even cycle realized by a positive component -/
namespace MatchingPTAS.Improvement
open SimpleGraph
open scoped Sym2
variable {n : ℕ}

theorem vertexClass_iff_reachable {E : Finset (Edge n)} {u v : Fin n} :
    u ∈ vertexClass E v ↔ (graphOf E).Reachable u v := by
  rw [mem_vertexClass]
  constructor
  · intro h
    have chain : Relation.EqvGen (adjacency E) u v := Quot.eqvGen_exact h
    clear h
    induction chain with
    | rel x y step =>
      by_cases h : x = y
      · subst x; exact .refl _
      · exact (show (graphOf E).Adj x y from ⟨h,step⟩).reachable
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨q⟩
    induction q with
    | nil => rfl
    | cons h q ih => exact (Quot.sound h.2).trans ih

theorem vertexClass_as_supp (E : Finset (Edge n)) (v : Fin n) :
    (vertexClass E v : Set (Fin n)) = ((graphOf E).connectedComponentMk v).supp := by
  ext u
  exact vertexClass_iff_reachable.trans (ConnectedComponent.eq.symm.trans
    ((graphOf E).connectedComponentMk v |>.mem_supp_iff u).symm)

/-- Every original class of the union of two matchings is alternating;
shared edges are isolated and hence cannot interrupt alternation. -/
theorem union_alternates {M K : Finset (Edge n)} (hm : IsMatching M) (hk : IsMatching K) :
    (graphOf (M ∪ K)).IsAlternating (graphOf M) := by
  intro v u z hn hu hz
  have split {x} (h : (graphOf (M ∪ K)).Adj v x) : (graphOf M).Adj v x ∨ (graphOf K).Adj v x := by
    obtain ⟨hne,e,he,hev,hex⟩ := h
    exact (Finset.mem_union.mp he).elim (fun he => .inl ⟨hne,e,he,hev,hex⟩)
      (fun he => .inr ⟨hne,e,he,hev,hex⟩)
  constructor
  · exact fun h₁ h₂ => hn (matching_neighbors_unique hm h₁ h₂)
  · intro h₂
    exact (split hu).resolve_right (fun h₁ => hn
      (matching_neighbors_unique hk h₁ ((split hz).resolve_left h₂)))

def PathOrEvenCycle {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
    (∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length ≤ Fintype.card V ∧ (∀ v, v ∈ p.support) ∧
      ∀ x y, G.Adj x y ↔ s(x,y) ∈ p.edges) ∨
    (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ Even p.length ∧ p.length ≤ Fintype.card V ∧ (∀ v, v ∈ p.support) ∧
      ∀ x y, G.Adj x y ↔ s(x,y) ∈ p.edges)

theorem order_of_vertexClass {M K : Finset (Edge n)} (hm : IsMatching M) (hk : IsMatching K)
    (s : Finset (Fin n)) {v : Fin n} (hs : vertexClass (M ∪ K) v = s) :
    let H := (graphOf (M ∪ K)).induce (s : Set (Fin n))
    H.IsAlternating ((graphOf M).comap (fun x : s => x.val)) ∧ PathOrEvenCycle H := by
  dsimp only
  let G := graphOf (M ∪ K)
  let H := G.induce (s : Set (Fin n))
  have alt : H.IsAlternating ((graphOf M).comap (fun x : s => x.val)) :=
    fun _ _ _ hne h₁ h₂ => union_alternates hm hk (fun h => hne (Subtype.ext h)) h₁ h₂
  have hset : (s : Set (Fin n)) = (G.connectedComponentMk v).supp := hs ▸ vertexClass_as_supp _ _
  have connected : H.Connected := by
    change (G.induce (s : Set (Fin n))).Connected
    rw [hset]
    exact (G.connectedComponentMk v).connected_toSimpleGraph
  have degree (x : s) : (H.neighborSet x).ncard ≤ 2 := by
    calc
      _ = (Subtype.val '' H.neighborSet x).ncard :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborSet x.val).ncard := Set.ncard_le_ncard (by rintro _ ⟨u,hu,rfl⟩;exact hu)
      _ ≤ 2 := union_degree hm hk _
  refine ⟨alt, ?_⟩
  rcases connected_path_or_cycle connected degree with ⟨a,b,p,hp,spans,edges⟩ | ⟨a,p,hp,spans,edges⟩
  · exact .inl ⟨a,b,p,hp,hp.length_lt.le,spans,edges⟩
  · have bound : p.length ≤ Fintype.card s := by simpa using hp.nodup_dropLast_support.length_le_card
    exact .inr ⟨a,p,hp,cycle_even alt p hp,bound,spans,edges⟩

/-- A positive component of `M ∪ K` contains no edge shared by `M` and
the original comparison `P`. A shared edge and its endpoints are an
isolated component for every surviving subset `K ⊆ P`. -/
theorem positive_excludes_common {M P K : Finset (Edge n)} (hm : IsMatching M) (hp : IsMatching P)
    (sub : K ⊆ P) (w : Edge n → ℕ) (s : Finset (Fin n)) {root : Fin n}
    (hroot : vertexClass (M ∪ K) root = s)
    (better : value w (inside (vertexClass (M ∪ K)) {s} M) <
      value w (inside (vertexClass (M ∪ K)) {s} K)) :
    ∀ e ∈ M, e.lo ∈ s → e ∉ P := by
  classical
  intro e he hinside hep
  let E := M ∪ K
  let key := vertexClass E
  have hcl : key e.lo = s := by
    rw [← hroot] at hinside ⊢
    exact vertexClass_eq_of_mem hinside
  let pair : Finset (Fin n) := {e.lo, e.hi}
  have eq_if_touches (f : Edge n) (hf : f ∈ E) (v : Fin n) (hv : v ∈ pair) (inc : f.Incident v) :
      f = e := by
    have heinc : e.Incident v := by simpa [pair, Edge.Incident] using hv
    exact (Finset.mem_union.mp hf).elim (fun h => hm v f h e he inc heinc)
      (fun h => hp v f (sub h) e hep inc heinc)
  have pairClosed : ∀ f ∈ E, f.lo ∈ pair ↔ f.hi ∈ pair := by
    intro f hf
    constructor
    · intro h; have eq := eq_if_touches f hf f.lo h (.inl rfl); subst f; simp [pair]
    · intro h; have eq := eq_if_touches f hf f.hi h (.inr rfl); subst f; simp [pair]
  have cap : s ⊆ pair := hcl ▸ vertexClass_sub_of_closed pairClosed (by simp [pair] : e.lo ∈ pair)
  have subset : inside key {s} K ⊆ inside key {s} M := by
    intro f hf
    obtain ⟨hfk, htag⟩ := Finset.mem_filter.mp hf
    have hs : key f.lo = s := Finset.mem_singleton.mp htag
    have hfin : f.lo ∈ s := hs ▸ mem_vertexClass.mpr rfl
    have ef := eq_if_touches f (Finset.mem_union_right _ hfk) f.lo (cap hfin) (.inl rfl)
    exact Finset.mem_filter.mpr ⟨ef ▸ he,htag⟩
  have hle : value w (inside key {s} K) ≤ value w (inside key {s} M) :=
    Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
  exact (Nat.not_lt_of_ge hle) better

/-- An alternating path or even cycle in the original symmetric difference.
Every incumbent edge of the component is removed; every surviving comparison
edge of the component is added. Their union is exactly the ordered path or
cycle, and the actual matching increases in integer weight. -/
def OrderedGain (M P : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n)) : Prop :=
  ∃ K ⊆ P, ∃ v : Fin n, vertexClass (M ∪ K) v = s ∧
    (∀ e ∈ M, e.lo ∈ s → e ∉ P) ∧
    (let H := (graphOf (M ∪ K)).induce (s : Set (Fin n))
     H.IsAlternating ((graphOf M).comap (fun x : s => x.val)) ∧ PathOrEvenCycle H) ∧
    (let next := flip (vertexClass (M ∪ K)) {s} M K
     IsMatching next ∧ value w M + 1 ≤ value w next)

theorem orderedGain_of_component {M P K : Finset (Edge n)} (hm : IsMatching M) (hp : IsMatching P)
    (sub : K ⊆ P) (w : Edge n → ℕ) (s : Finset (Fin n)) {v : Fin n}
    (hs : vertexClass (M ∪ K) v = s)
    (hnext : IsMatching (flip (vertexClass (M ∪ K)) {s} M K) ∧
       value w M + 1 ≤ value w (flip (vertexClass (M ∪ K)) {s} M K)) :
    OrderedGain M P w s := by
  have eq := value_flip (vertexClass (M ∪ K)) {s} M K w
  have strict : value w (inside (vertexClass (M ∪ K)) {s} M) <
    value w (inside (vertexClass (M ∪ K)) {s} K) := by have := hnext.2; omega
  exact ⟨K,sub,v,hs,positive_excludes_common hm hp sub w s hs strict,
    order_of_vertexClass hm (hp.mono sub) s hs, hnext⟩

end MatchingPTAS.Improvement
