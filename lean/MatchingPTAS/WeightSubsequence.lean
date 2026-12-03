import MatchingPTAS.PrefixInput

/-! Restricting a uniform physical stream to a predetermined set of records
gives the exact uniform order on those records. The proof conditions on the
last physical arrival. It never assumes independence across weight blocks. -/
namespace MatchingPTAS.WeightSubsequence
open Finset PrefixOrders
variable {α γ : Type*} [DecidableEq α] [DecidableEq γ]

private theorem last_sum (S : Finset α) (hS : S.Nonempty) (f : List α → ℝ) :
    (∑ q ∈ orders S, f q)=∑ x ∈ S, ∑ p ∈ orders (S.erase x), f (p++[x]) := by
  classical
  rw [sum_sigma']
  symm
  apply sum_bij (fun (a : (x : α) × List α) _ => a.2++[a.1])
  · intro a ha
    obtain ⟨hx,hp⟩ := mem_sigma.mp ha
    have ne : a.1 ∉ a.2 := fun h => (notMem_erase a.1 S)
      (order_set hp ▸ List.mem_toFinset.mpr h)
    apply order_of
    · apply List.nodup_append.mpr ⟨order_nodup hp,by simp,?_⟩
      intro x hx y hy eq
      have hy' := List.mem_singleton.mp hy
      exact ne ((eq.trans hy') ▸ hx)
    · simp [order_set hp,hx]
  · intro a ha b hb h
    have eq := congrArg List.reverse h
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at eq
    obtain ⟨x,h⟩ := eq
    cases a; cases b
    simp_all
  · intro q hq
    induction q using List.reverseRecOn with
    | nil =>
      exfalso
      have := order_length hq
      have := card_pos.mpr hS
      simp_all
    | append_singleton p x _ =>
      have eq := order_set hq
      have hx : x ∈ S := eq ▸ List.mem_toFinset.mpr (by simp)
      obtain ⟨hn,_,hd⟩ := List.nodup_append.mp (order_nodup hq)
      have ne : x ∉ p := fun h => hd x h x (by simp) rfl
      have hp : p.toFinset=S.erase x := by
        rw [←eq]; ext a
        by_cases h : a=x
        · subst a; simp [ne]
        · simp [h]
      exact ⟨⟨x,p⟩,mem_sigma.mpr ⟨hx,order_of hn hp⟩,rfl⟩
  · intro _ _; rfl

theorem last_mean (S : Finset α) (hS : S.Nonempty) (f : List α → ℝ) :
    (S.card:ℝ)*orderMean S f=∑ x ∈ S, orderMean (S.erase x) (fun p => f (p++[x])) := by
  classical
  unfold orderMean
  rw [last_sum S hS f]
  have hfact : ((S.card-1).factorial:ℝ)*S.card=(S.card.factorial:ℝ) := by
    have hp : 0 < S.card := card_pos.mpr hS
    cases h : S.card with
    | zero => omega
    | succ k => simp [Nat.factorial_succ,mul_comm]
  have replace := sum_congr (s₁:=S) rfl (fun x hx => congrArg
    (fun a : ℕ => (∑ p ∈ orders (S.erase x), f (p++[x]))/(a.factorial:ℝ)) (card_erase_of_mem hx))
  rw [replace,←sum_div,←hfact]
  field_simp

theorem filter_mean (S : Finset α) (keep : α → Bool) (f : List α → ℝ) :
    orderMean S (fun q => f (q.filter keep))=orderMean (S.filter (fun x => keep x)) f := by
  classical
  induction S using Finset.strongInductionOn generalizing f
  case _ S ih =>
    let T := S.filter (fun x => keep x)
    by_cases hs : S.Nonempty
    · have recurse := last_mean S hs (fun q => f (q.filter keep))
      have terms (x : α) (hx : x ∈ S) : orderMean (S.erase x) (fun p => f ((p++[x]).filter keep)) =
          if keep x then orderMean (T.erase x) (fun p => f (p++[x])) else orderMean T f := by
        by_cases hk : keep x
        · simp only [List.filter_append,List.filter_cons_of_pos hk,List.filter_nil,if_pos hk]
          rw [ih _ (erase_ssubset hx) (fun p => f (p++[x]))]
          congr 1
          ext a; simp [T, and_comm, and_left_comm]
        · simp only [List.filter_append,List.filter_cons_of_neg hk,List.filter_nil,List.append_nil,if_neg hk]
          rw [ih _ (erase_ssubset hx)]
          congr 1
          ext a
          by_cases h : a=x <;> simp_all [T]
      rw [sum_congr rfl terms] at recurse
      have diff := sum_ite (s:=S) (p:=fun x => keep x) (f:=fun x => orderMean (T.erase x) (fun p => f (p++[x])))
        (g:=fun _ => orderMean T f)
      rw [diff] at recurse
      have hcompl : (S.filter (fun x => ¬keep x))=S \ T := by ext; simp [T]; tauto
      rw [hcompl] at recurse
      have ht : (∑ x ∈ T,orderMean (T.erase x) (fun p => f (p++[x])))=(T.card:ℝ)*orderMean T f := by
        by_cases hT : T.Nonempty
        · exact (last_mean T hT f).symm
        · rw [not_nonempty_iff_eq_empty.mp hT]; simp
      change (S.card:ℝ)*_=(∑ x ∈ T, _)+_ at recurse
      rw [ht] at recurse
      simp only [sum_const,nsmul_eq_mul] at recurse
      have c := card_sdiff_add_card_eq_card (s:=T) (t:=S) (filter_subset _ _)
      have cr : ((S \ T).card:ℝ)+T.card=S.card := by exact_mod_cast c
      rw [←add_mul,add_comm,cr] at recurse
      exact mul_left_cancel₀ (by exact_mod_cast (card_pos.mpr hs).ne') recurse
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [orderMean,orders]

/-- Relabeling records injectively on the support, e.g. replacing their
weights by positive rounded integers, preserves the uniform order. -/
theorem map_mean (S : Finset α) (rec : α → γ) (inj : Set.InjOn rec (S:Set α)) (f : List γ → ℝ) :
    orderMean S (fun q => f (q.map rec))=orderMean (S.image rec) f := by
  classical
  by_cases hs : S.Nonempty
  · let back (y : γ) : α :=
      if h : ∃ a ∈ S, rec a=y then h.choose else hs.choose
    have left (a) (ha : a ∈ S) : back (rec a)=a := by
      let h : ∃ x ∈ S, rec x=rec a := ⟨a,ha,rfl⟩
      unfold back
      rw [dif_pos h]
      exact inj h.choose_spec.1 ha h.choose_spec.2
    have RL (y) (hy : y ∈ S.image rec) : back y ∈ S ∧ rec (back y)=y := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      rw [left _ ha]; exact ⟨ha,rfl⟩
    have LM (q : List α) (hq : q ∈ orders S) : (q.map rec).map back=q := by
      rw [List.map_map]
      calc
        _ = q.map id := List.map_congr_left (fun a ha => left a (order_set hq ▸ List.mem_toFinset.mpr ha))
        _ = _ := by simp
    unfold orderMean
    rw [card_image_of_injOn inj]
    congr 1
    apply sum_bij (fun q _ => q.map rec)
    · intro q hq
      apply order_of
      · apply (order_nodup hq).map_on
        intro x hx y hy eq
        exact inj (order_set hq ▸ List.mem_toFinset.mpr hx) (order_set hq ▸ List.mem_toFinset.mpr hy) eq
      · ext y; simp only [List.mem_toFinset,List.mem_map,mem_image,←order_set hq,List.mem_toFinset]
    · intro x hx y hy eq
      rw [←LM x hx,←LM y hy,eq]
    · intro q hq
      have hR (y) (hy : y ∈ q) := RL y (order_set hq ▸ List.mem_toFinset.mpr hy)
      have back_inj : ∀ y ∈ q, ∀ z ∈ q, back y=back z → y=z := by
        intro y hy z hz eq
        rw [←(hR y hy).2,←(hR z hz).2,eq]
      have hRM : (q.map back).map rec=q := by
        rw [List.map_map]
        calc
          _ = q.map id := List.map_congr_left (fun y hy => (hR y hy).2)
          _ = _ := by simp
      refine ⟨q.map back,order_of ((order_nodup hq).map_on back_inj) ?_,hRM⟩
      ext x
      constructor
      · intro h; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact (hR y hy).1
      · intro hx
        have hy : rec x ∈ q := List.mem_toFinset.mp (order_set hq ▸ mem_image_of_mem rec hx)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rec x,hy,left x hx⟩)
    · intro _ _; rfl
  · rw [not_nonempty_iff_eq_empty.mp hs]; simp [orderMean,orders]

end MatchingPTAS.WeightSubsequence
