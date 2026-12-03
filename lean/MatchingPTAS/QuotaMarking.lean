import MatchingPTAS.QuotaPermutation

/-! Conditional on a Bernoulli subset of the remaining records, the two
orders can be sampled independently. This kernel retains both orders, so the
next window may depend on the order seen in the first. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset PrefixOrders
variable {α : Type*} [DecidableEq α]

def markedOrders (p : ℝ) (S : Finset α) (f : List α → List α → ℝ) :=
  ∑ U∈S.powerset,markMass p S U * orderMean U (fun x => orderMean (S \ U) (f x))

theorem orders_of_split (S U : Finset α) (hU : U⊆S) (x y : List α) :
    x∈orders U ∧ y∈orders (S \ U) ↔ x++y∈orders S ∧ x.toFinset=U := by
  constructor
  · rintro ⟨hx,hy⟩
    have xs := order_set hx
    have ys := order_set hy
    refine ⟨order_of (List.nodup_append.mpr ⟨order_nodup hx,order_nodup hy,?_⟩) ?_,xs⟩
    · intro a ha b hb eq
      subst b
      have one : a∈U := xs ▸ List.mem_toFinset.mpr ha
      have two : a∈S \ U := ys ▸ List.mem_toFinset.mpr hb
      exact (Finset.mem_sdiff.mp two).2 one
    · rw [List.toFinset_append,xs,ys,Finset.union_sdiff_of_subset hU]
  · rintro ⟨hxy,rfl⟩
    obtain ⟨hx,hy,dis⟩ := List.nodup_append.mp (order_nodup hxy)
    have both := order_set hxy
    rw [List.toFinset_append] at both
    refine ⟨order_of hx rfl,order_of hy ?_⟩
    ext a
    constructor
    · intro h
      exact mem_sdiff.mpr ⟨(congrArg (fun A => a∈A) both).mp (mem_union_right _ h),
        fun hx => dis a (List.mem_toFinset.mp hx) a (List.mem_toFinset.mp h) rfl⟩
    · intro h
      have hh := (congrArg (fun A => a∈A) both).mpr (mem_sdiff.mp h).1
      exact (mem_union.mp hh).resolve_left (mem_sdiff.mp h).2

theorem order_pair_atom (S U : Finset α) (x y : List α) :
    orderMean U (fun a => orderMean (S \ U) (fun b => if a=x ∧ b=y then 1 else 0)) =
    if x∈orders U ∧ y∈orders (S \ U) then 1/((U.card.factorial:ℝ)*(S \ U).card.factorial) else 0 := by
  classical
  unfold orderMean
  have inn (a : List α) : (∑ b∈orders (S \ U), if a=x ∧ b=y then (1:ℝ) else 0) =
      if a=x ∧ y∈orders (S \ U) then 1 else 0 := by
    by_cases eq : a=x <;> simp [eq]
  simp_rw [inn]
  by_cases hy : y∈orders (S \ U) <;> by_cases hx : x∈orders U <;>
    simp [hx,hy,div_eq_mul_inv,Finset.sum_ite_eq',mul_comm]

theorem marked_split_atom (S : Finset α) (p : ℝ) (x y : List α) :
    markedOrders p S (fun a b => if a=x ∧ b=y then 1 else 0) =
    if x++y∈orders S then p^x.length*(1-p)^y.length/((x.length.factorial:ℝ)*y.length.factorial) else 0 := by
  classical
  unfold markedOrders
  simp_rw [order_pair_atom]
  by_cases hxy : x++y∈orders S
  · rw [if_pos hxy,Finset.sum_eq_single x.toFinset]
    · obtain ⟨hx,hy,_⟩ := List.nodup_append.mp (order_nodup hxy)
      have xs : x.toFinset⊆S := by
        have eq := order_set hxy
        rw [List.toFinset_append] at eq
        exact eq ▸ subset_union_left
      have hpair := (orders_of_split S x.toFinset xs x y).mpr ⟨hxy,rfl⟩
      rw [if_pos hpair]
      have xc := order_length hpair.1
      have yc := order_length hpair.2
      have sub := card_sdiff_of_subset xs
      have len : S.card-x.toFinset.card=y.length := sub.symm.trans yc.symm
      rw [← xc] at len
      simp only [markMass,← xc,← yc,len]
      ring
    · intro U hU ne
      have fail : ¬(x∈orders U ∧ y∈orders (S \ U)) := fun hp => ne (order_set hp.1).symm
      simp [fail]
    · intro no
      have eq := order_set hxy
      rw [List.toFinset_append] at eq
      exact False.elim (no (Finset.mem_powerset.mpr (eq ▸ subset_union_left)))
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro U hu
    have fail : ¬(x∈orders U ∧ y∈orders (S \ U)) := fun hp =>
      hxy ((orders_of_split S U (Finset.mem_powerset.mp hu) x y).mp hp).1
    simp [fail]

end MatchingPTAS.Resources
