import MatchingPTAS.WeightSparseBank
import Mathlib.Data.Finset.Fold
import MatchingPTAS.WeightBlockInput

/-! The keys and the retirement threshold of the actual running bank are
computed from the current record and the largest weight encountered so far. -/
namespace MatchingPTAS.WeightBlocks
open Finset WeightSparseBank
variable {n b : ℕ}
abbrev Key (b : ℕ) := Fin b × ℤ

def hits (b : ℕ) (x : Record n) : Finset (Key b) :=
  (univ.filter (fun i : Fin b => (Int.log b x.weight - (i:ℤ)) % b ≠ 0)).image
    (fun i => (i,WeightClasses.block b i (Int.log b x.weight)))

theorem mem_hits (x : Record n) (k : Key b) :
    k ∈ hits b x ↔ accepts b k.1 k.2 x.weight := by
  classical
  obtain ⟨u,v⟩ := k
  rw [accepts_spec]
  simp only [hits,WeightClasses.kept,mem_image,mem_filter,mem_univ,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨i,h,hi,hj⟩; subst i; exact ⟨h,hj⟩
  · rintro ⟨h,h'⟩; exact ⟨u,h,rfl,h'⟩

noncomputable def rules (n b : ℕ) : Rules (Key b) (Record n) where
  value := Record.weight
  hits := hits b
  enabled := fun m k => decide ((m:ℝ) < (b:ℝ)*n*(scale b k.1 k.2*(b:ℝ)^(b-1)))
  earlier := fun _ _ h _ hh => decide_eq_true (lt_of_le_of_lt (Rat.cast_le.mpr h) (of_decide_eq_true hh))

theorem max_nonneg (q : List (Record n)) : 0 ≤ (shape (rules n b) q).maximum := by
  induction q using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton q x ih => rw [shape_append]; exact ih.trans (le_max_left _ _)

theorem max_dominates (q : List (Record n)) (x : Record n) (hx : x ∈ q) :
    x.weight ≤ (shape (rules n b) q).maximum := by
  induction q using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton q y ih =>
    rw [shape_append]
    rcases List.mem_append.mp hx with old | last
    · exact (ih old).trans (le_max_left _ _)
    · rw [List.mem_singleton.mp last]; exact le_max_right _ _

theorem max_upper (q : List (Record n)) (m : ℚ) (hm : 0 ≤ m) (all : ∀ x ∈ q, x.weight ≤ m) :
    (shape (rules n b) q).maximum ≤ m := by
  induction q using List.reverseRecOn with
  | nil => exact hm
  | append_singleton q x ih =>
    rw [shape_append]
    exact max_le (ih (fun y hy => all y (List.mem_append_left _ hy))) (all x (by simp))

def maximum (G : GraphInput n) : ℚ := G.records.fold max 0 Record.weight

theorem max_eq (G : GraphInput n) (q : List (Record n)) (hq : q ∈ G.orders) :
    (shape (rules n b) q).maximum=maximum G := by
  have hq' : q.toFinset=G.records := PrefixOrders.order_set hq
  have same (x : Record n) : x ∈ q ↔ x ∈ G.records := by rw [←hq']; simp
  apply le_antisymm
  · apply max_upper _ _ ((le_fold_max _).mpr (Or.inl le_rfl))
    intro x hx; exact (le_fold_max _).mpr (Or.inr ⟨x,(same x).mp hx,le_rfl⟩)
  · exact (fold_max_le _).mpr ⟨max_nonneg q,fun x hx => max_dominates q x ((same x).mpr hx)⟩

theorem live_spec (q : List (Record n)) (k : Key b) :
    k ∈ (shape (rules n b) q).keys ↔ (rules n b).enabled (shape (rules n b) q).maximum k ∧
      ∃ x ∈ q, k ∈ hits b x := by
  induction q using List.reverseRecOn with
  | nil => simp [shape]
  | append_singleton q x ih =>
    rw [shape_append]
    let r := rules n b
    let old := shape r q
    have prev : r.enabled (update r old x).maximum k → r.enabled old.maximum k :=
      r.earlier _ _ (le_max_left _ _) k
    change k ∈ (old.keys ∪ hits b x).filter _ ↔ _
    rw [mem_filter,mem_union]
    change k ∈ old.keys ↔ _ at ih
    rw [ih]
    simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
    dsimp only [r,old,update] at prev ⊢
    constructor
    · rintro (⟨⟨_,hist⟩,now⟩ | ⟨first,now⟩)
      · exact ⟨now,Or.inl hist⟩
      · exact ⟨now,Or.inr first⟩
    · rintro ⟨now,hist | first⟩
      · exact Or.inl ⟨⟨prev now,hist⟩,now⟩
      · exact Or.inr ⟨first,now⟩

noncomputable def live (G : GraphInput n) (b : ℕ) : Finset (Key b) :=
  (G.records.biUnion (hits b)).filter (fun k => (rules n b).enabled (maximum G) k)

theorem keys_eq (G : GraphInput n) (q : List (Record n)) (hq : q ∈ G.orders) :
    (shape (rules n b) q).keys=live G b := by
  ext k
  rw [live_spec,max_eq G q hq]
  have eq : q.toFinset=G.records := PrefixOrders.order_set hq
  simp only [live,mem_filter,mem_biUnion,←eq,List.mem_toFinset]
  tauto

theorem each_count {n b : ℕ} (hn : 0 < n) (hb : 1 < b) (q : List (Record n)) (i : Fin b) :
    let ks := ((shape (rules n b) q).keys.filter (fun k => k.1=i)).image Prod.snd
    ks.card ≤ b+Nat.log b n+1 := by
  classical
  let m := (shape (rules n b) q).maximum
  let ks := ((shape (rules n b) q).keys.filter (fun k => k.1=i)).image Prod.snd
  have spec (j : ℤ) (hj : j ∈ ks) : (rules n b).enabled m (i,j) ∧ ∃ x ∈ q, (i,j) ∈ hits b x := by
    obtain ⟨⟨i',j'⟩,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨h,hi⟩ := mem_filter.mp hk
    change i'=i at hi
    subst i'
    exact (live_spec q _).mp h
  by_cases hs : ks.Nonempty
  · obtain ⟨j,hj⟩ := hs
    obtain ⟨x,hx,_⟩ := (spec j hj).2
    have hm : 0 < (m:ℝ) := by exact_mod_cast lt_of_lt_of_le x.positive (max_dominates (b:=b) q x hx)
    apply WeightRetirement.live_block_count hn hb (m:ℝ) hm i ks
    · intro j hj
      obtain ⟨x,hx,accept⟩ := (spec j hj).2
      obtain ⟨hk,id⟩ := (accepts_spec _ _ _ _).mp ((mem_hits _ _).mp accept)
      have range := WeightClasses.real_block_range hb i (by exact_mod_cast x.positive : 0 < (x.weight:ℝ))
        (WeightModel.rat_log_cast hb _ ▸ hk)
      rw [WeightModel.rat_log_cast hb,id] at range
      exact range.1.trans (by exact_mod_cast max_dominates (b:=b) q x hx)
    · intro j hj
      have h := of_decide_eq_true (spec j hj).1
      apply (div_lt_iff₀ (show 0 < (b:ℝ)*n by positivity)).mpr
      change (m:ℝ) < ((b:ℝ)*n)*(scale b i j*(b:ℝ)^(b-1)) at h
      rw [mul_comm ((b:ℝ)*n)] at h
      exact h
  · change ks.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs]; simp

theorem prefix_count (hn : 0<n) (hb : 1<b) (q : List (Record n)) :
    (shape (rules n b) q).keys.card ≤ b*(b+Nat.log b n+1) := by
  classical
  let S := (shape (rules n b) q).keys
  have cross (i : Fin b) : (S.filter (fun k => k.1=i)).card ≤ b+Nat.log b n+1 := by
    have h := each_count hn hb q i
    have inj : Set.InjOn Prod.snd (↑(S.filter (fun k => k.1=i)) : Set (Key b)) := by
      intro x hx y hy eq
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    exact (card_image_of_injOn inj).symm.le.trans h
  have eq := sum_fiberwise_of_maps_to (s:=S) (t:=univ) (g:=Prod.fst) (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  have eq' : (∑ i : Fin b,(S.filter (fun k => k.1=i)).card)=S.card := by exact_mod_cast eq
  change S.card ≤ _
  rw [←eq']
  exact (sum_le_sum (fun i _ => cross i)).trans_eq (by simp)

theorem live_count (G : GraphInput n) (hn : 0<n) (hb : 1<b) :
    (live G b).card ≤ b*(b+Nat.log b n+1) := by
  let q := G.records.toList
  have hq : q ∈ G.orders := (G.mem_orders q).mpr (.refl _)
  rw [←keys_eq G q hq]
  exact prefix_count hn hb q

/-- Actual simultaneous storage on every prefix, stated for any specified
per-copy state cost. There is one running maximum in addition to this sum. -/
theorem active_words {σ : Type} (init : PMF σ) (step : Key b → σ → Record n → PMF σ)
    (q : List (Record n)) (s : State (Key b) σ) (hs : s ∈ (run (rules n b) init step q).support)
    (hn : 0<n) (hb : 1<b) (cost : Key b → σ → ℕ) (B : ℕ)
    (bounded : ∀ k : s.layout.keys, cost k (s.values k) ≤ B) :
    (∑ k : s.layout.keys, cost k (s.values k)) ≤ (b*(b+Nat.log b n+1))*B := by
  apply (sum_le_sum (fun k _ => bounded k)).trans
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  apply Nat.mul_le_mul_right
  rw [shape_law (rules n b) init step q s hs]
  exact prefix_count hn hb q

end MatchingPTAS.WeightBlocks
