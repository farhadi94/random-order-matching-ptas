import MatchingPTAS.Stream
import MatchingPTAS.PrefixSampling

/-! Exact finite disintegration of an actual uniform record permutation.
Conditional on the tail set, the ordered prefix is uniform on its complement. -/
namespace MatchingPTAS.PrefixOrders
open Finset
variable {α : Type*} [DecidableEq α]

noncomputable def orders (S : Finset α) := S.toList.permutations.toFinset
theorem mem_orders {S : Finset α} {q : List α} : q ∈ orders S ↔ q.Perm S.toList := by simp [orders]
theorem order_length {S : Finset α} {q : List α} (h : q ∈ orders S) : q.length=S.card := by
  simpa using (mem_orders.mp h).length_eq
theorem order_nodup {S : Finset α} {q : List α} (h : q ∈ orders S) : q.Nodup :=
  ((mem_orders.mp h).nodup_iff).mpr S.nodup_toList
theorem order_set {S : Finset α} {q : List α} (h : q ∈ orders S) : q.toFinset=S := by
  simpa using List.toFinset_eq_of_perm q S.toList (mem_orders.mp h)
theorem order_of {S : Finset α} {q : List α} (hn : q.Nodup) (hs : q.toFinset=S) : q ∈ orders S :=
  mem_orders.mpr (List.perm_of_nodup_nodup_toFinset_eq hn S.nodup_toList (by simpa using hs))
theorem card_orders (S : Finset α) : (orders S).card=S.card.factorial := by
  unfold orders
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList)]
  simp [List.length_permutations]

noncomputable def orderMean (S : Finset α) (f : List α → ℝ) :=
  (∑ q ∈ orders S, f q)/(S.card.factorial:ℝ)

private theorem split {S : Finset α} {q : List α} (hq : q ∈ orders S) (N : ℕ) (_hN : N ≤ S.card) :
    (q.drop N).toFinset ∈ S.powersetCard (S.card-N) ∧
    q.take N ∈ orders (S \ (q.drop N).toFinset) ∧ q.drop N ∈ orders (q.drop N).toFinset := by
  let p := q.take N
  let t := q.drop N
  have qeq : p++t=q := List.take_append_drop _ _
  have hn := order_nodup hq
  have hparts : (p++t).Nodup := qeq ▸ hn
  obtain ⟨hp,ht,hd⟩ := List.nodup_append.mp hparts
  have hpair : p.toFinset ∪ t.toFinset=S := by rw [← List.toFinset_append,qeq,order_set hq]
  have hdis : Disjoint p.toFinset t.toFinset := disjoint_left.mpr (fun e he he' =>
    hd e (List.mem_toFinset.mp he) e (List.mem_toFinset.mp he') rfl)
  have hprefix : p.toFinset=S \ t.toFinset := by
    rw [← hpair,union_sdiff_right]; exact (sdiff_eq_left.mpr hdis).symm
  refine ⟨mem_powersetCard.mpr ⟨hpair ▸ subset_union_right,?_⟩,order_of hp hprefix,order_of ht rfl⟩
  rw [List.toFinset_card_of_nodup ht]
  simp [t,order_length hq]

private theorem concat {S T : Finset α} (hT : T ⊆ S) {p t : List α}
    (hp : p ∈ orders (S \ T)) (ht : t ∈ orders T) : p++t ∈ orders S := by
  apply order_of
  · refine List.nodup_append.mpr ⟨order_nodup hp,order_nodup ht,?_⟩
    intro e h₁ f h₂ heq
    subst f
    have hp' : e ∈ S \ T := order_set hp ▸ List.mem_toFinset.mpr h₁
    exact (mem_sdiff.mp hp').2 (order_set ht ▸ List.mem_toFinset.mpr h₂)
  · rw [List.toFinset_append,order_set hp,order_set ht,sdiff_union_of_subset hT]

/-- An unnormalized fiber formula valid for *any* real-valued statistic
of the unordered omitted set and ordered retained prefix. -/
theorem split_sum (S : Finset α) (N : ℕ) (hN : N ≤ S.card) (F : Finset α → List α → ℝ) :
    (∑ q ∈ orders S, F (q.drop N).toFinset (q.take N)) =
      ((S.card-N).factorial:ℝ)*∑ T ∈ S.powersetCard (S.card-N), ∑ p ∈ orders (S \ T), F T p := by
  classical
  have maps (q) (hq : q ∈ orders S) : (q.drop N).toFinset ∈ S.powersetCard (S.card-N) :=
    (split hq N hN).1
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  apply sum_congr rfl
  intro T hT
  have subset := (mem_powersetCard.mp hT).1
  have hcard := (mem_powersetCard.mp hT).2
  have plen (p) (hp : p ∈ orders (S \ T)) : p.length=N := by
    rw [order_length hp,card_sdiff_of_subset subset,hcard]; omega
  have pfirst (p t : List α) (hp : p.length=N) : (p++t).take N=p := by rw [← hp,List.take_left]
  have tlast (p t : List α) (hp : p.length=N) : (p++t).drop N=t := by rw [← hp,List.drop_left]
  let B := (orders S).filter (fun q => (q.drop N).toFinset=T)
  let C := (orders (S \ T)) ×ˢ (orders T)
  have eq : (∑ a ∈ C, F T a.1) = ∑ q ∈ B, F (q.drop N).toFinset (q.take N) := by
    apply sum_bij (fun a _ => a.1++a.2)
    · intro a ha
      obtain ⟨hp,ht⟩ := mem_product.mp ha
      exact mem_filter.mpr ⟨concat subset hp ht,by rw [tlast _ _ (plen _ hp),order_set ht]⟩
    · intro a ha b hb e
      have pa := plen _ (mem_product.mp ha).1
      have pb := plen _ (mem_product.mp hb).1
      have h := congrArg (List.take N) e; have h' := congrArg (List.drop N) e
      simp only [pfirst _ _ pa,pfirst _ _ pb] at h
      simp only [tlast _ _ pa,tlast _ _ pb] at h'
      exact Prod.ext h h'
    · intro q hq
      obtain ⟨hq,heq⟩ := mem_filter.mp hq
      obtain ⟨_,hp,ht⟩ := split hq N hN
      rw [heq] at hp ht
      exact ⟨(q.take N,q.drop N),mem_product.mpr ⟨hp,ht⟩,List.take_append_drop _ _⟩
    · intro a ha
      obtain ⟨hp,ht⟩ := mem_product.mp ha
      rw [pfirst _ _ (plen _ hp),tlast _ _ (plen _ hp),order_set ht]
  rw [← eq]
  dsimp [C]
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,card_orders,hcard,←mul_sum]

theorem split_mean (S : Finset α) (N : ℕ) (hN : N ≤ S.card) (F : Finset α → List α → ℝ) :
    orderMean S (fun q => F (q.drop N).toFinset (q.take N)) =
    PrefixSampling.subsetMean S (S.card-N) (fun T => orderMean (S \ T) (F T)) := by
  classical
  unfold orderMean PrefixSampling.subsetMean
  rw [split_sum S N hN F,card_powersetCard]
  have each (T) (hT : T ∈ S.powersetCard (S.card-N)) : (S \ T).card = N := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hT).1,(mem_powersetCard.mp hT).2]; omega
  have fix := sum_congr (s₁ := S.powersetCard (S.card-N)) rfl (fun T hT =>
    congrArg (fun j : ℕ => (∑ p ∈ orders (S \ T), F T p)/(j.factorial:ℝ)) (each T hT))
  rw [fix,←sum_div]
  have count := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le S.card N)
  rw [Nat.sub_sub_self hN] at count
  have c : (S.card.choose (S.card-N):ℝ)*(S.card-N).factorial*(N.factorial:ℝ)=S.card.factorial :=
    by exact_mod_cast count
  have hpos : 0 < (S.card.choose (S.card-N):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
  field_simp
  linarith only [congrArg (fun x : ℝ => x*(∑ T ∈ S.powersetCard (S.card-N), ∑ p ∈ orders (S \ T), F T p)) c]

end MatchingPTAS.PrefixOrders
