import MatchingPTAS.ClockPrefixLoss
import MatchingPTAS.PrefixInput

/-! The early weighted clock event is the prefix of an actual uniform
permutation of physical input records. -/
namespace MatchingPTAS.ClockPrefix
open Finset Concentration ArrivalOrder UnknownLength PrefixOrders
variable {m K n : ℕ}

noncomputable def cutLength (z : Fin m → Fin (K+1)) (b : ℕ) :=
  (univ.filter (fun i => (z (categorySort z i)).val < b)).card

private theorem initial_segment (f : Fin m → Fin (K+1)) (mono : Monotone f) (b : ℕ) (i : Fin m) :
    (f i).val<b ↔ i.val < (univ.filter (fun j => (f j).val<b)).card := by
  let E := univ.filter (fun j => (f j).val<b)
  constructor
  · intro hi
    have sub : Iic i ⊆ E := by
      intro j hj; exact mem_filter.mpr ⟨mem_univ j,lt_of_le_of_lt (mono (mem_Iic.mp hj)) hi⟩
    have hh := card_le_card sub
    rw [Fin.card_Iic] at hh
    exact Nat.lt_of_succ_le hh
  · intro hi
    by_contra! hn
    have sub : E ⊆ Iio i := by
      intro j hj; apply mem_Iio.mpr
      by_contra! h; exact (not_lt_of_ge (hn.trans (mono h))) (mem_filter.mp hj).2
    have hh := card_le_card sub
    simp only [Fin.card_Iio] at hh
    exact (not_lt_of_ge hh) hi

theorem marked_sorted (z : Fin m → Fin (K+1)) (π : Equiv.Perm (Fin m)) (b : ℕ) (r : Fin m → ℝ) :
    marked (univ.filter (fun t : Fin (K+1) => t.val<b)) r (labelClocks z π) =
    ∑ i : Fin m, if i.val<cutLength z b then r (streamOrder z π i) else 0 := by
  unfold marked
  rw [← Equiv.sum_comp (streamOrder z π)]
  apply sum_congr rfl
  intro i _
  simp only [labelClocks_streamOrder,mem_filter,mem_univ,true_and]
  exact if_congr (initial_segment _ (categorySort_monotone z) b i) rfl rfl

noncomputable def recordAt (G : GraphInput n) : Fin G.records.card ≃ ↥G.records :=
  (Fintype.equivFinOfCardEq (show Fintype.card ↥G.records=G.records.card by simp)).symm

noncomputable def streamList (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card)) : List (Record n) :=
  List.ofFn (fun i => (recordAt G (π i)).val)

theorem list_mem_orders (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card)) :
    streamList G π ∈ G.orders := by
  classical
  apply order_of
  · apply List.nodup_ofFn.mpr
    exact Subtype.val_injective.comp ((recordAt G).injective.comp π.injective)
  · ext x
    simp only [streamList,List.mem_toFinset,List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩; exact (recordAt G (π i)).property
    · intro hx
      use π.symm ((recordAt G).symm ⟨x,hx⟩)
      simp

/-- The same uniform order distribution in the streaming specification,
using indices only to analyze the coupled clocks. -/
theorem record_order_law (G : GraphInput n) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin G.records.card))).map (streamList G)=G.uniformOrder := by
  classical
  let A := Equiv.Perm (Fin G.records.card)
  have inj : Function.Injective (streamList G) := by
    intro p q eq
    have h := List.ofFn_injective (show List.ofFn (fun i => (recordAt G (p i)).val)=
      List.ofFn (fun i => (recordAt G (q i)).val) from eq)
    apply Equiv.ext; intro i; exact (recordAt G).injective (Subtype.ext (congrFun h i))
  let embed (p : A) : ↥G.orders := ⟨streamList G p,list_mem_orders G p⟩
  have cardeq : Fintype.card A = Fintype.card ↥G.orders := by
    rw [Fintype.card_coe]
    change Fintype.card (Equiv.Perm (Fin G.records.card)) = (orders G.records).card
    simp [card_orders,Fintype.card_perm]
  have surj := (Fintype.bijective_iff_injective_and_card embed).mpr
    ⟨fun _ _ he => inj (congrArg Subtype.val he),cardeq⟩
  apply PMF.ext
  intro q
  by_cases hq : q ∈ G.orders
  · obtain ⟨p,hp⟩ := surj.2 ⟨q,hq⟩
    have hp' : streamList G p=q := congrArg Subtype.val hp
    rw [PMF.map_apply,tsum_eq_single p]
    · rw [if_pos hp'.symm,PMF.uniformOfFintype_apply,G.uniformOrder_mass q ((G.mem_orders q).mp hq)]
      simp [Fintype.card_perm,records_card]
    · intro a ha
      exact if_neg (fun h => ha (inj (h.symm.trans hp'.symm)))
  · have hz : G.uniformOrder q=0 := (G.uniformOrder.apply_eq_zero_iff q).mpr
      (fun h => hq ((G.mem_orders q).mpr ((G.uniformOrder_support q).mp h)))
    rw [hz,PMF.map_apply]
    have hn (p) : q ≠ streamList G p := fun h => hq (h ▸ list_mem_orders G p)
    simp only [if_neg (hn _),tsum_zero]

theorem coupled_record_order (G : GraphInput n) (z : Fin G.records.card → Fin (K+1)) :
    ((PMF.uniformOfFintype (Equiv.Perm (Fin G.records.card))).map (streamOrder z)).map (streamList G)
      =G.uniformOrder := by rw [uniform_order_given_clocks,record_order_law]

end MatchingPTAS.ClockPrefix
