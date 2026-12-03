import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! A graph-level proof of the descending weight-band greedy merge.
`ends` gives the actual endpoints of each edge. The list is supplied in
nondecreasing band order, and the algorithm processes it from the right.
-/
namespace MatchingPTAS.WeightMerge
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- Pairwise vertex-disjoint edge sets, allowing any representation of edges. -/
def IsMatching (ends : E → Finset V) (s : Finset E) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → Disjoint (ends e) (ends f)

/-- Process the rightmost edge first, accepting if both endpoints are free. -/
def greedy (ends : E → Finset V) : List E → Finset E
  | [] => ∅
  | e :: es => let s := greedy ends es
               if ∀ f ∈ s, Disjoint (ends e) (ends f) then insert e s else s

theorem greedy_sub (ends : E → Finset V) (xs : List E) :
    greedy ends xs ⊆ xs.toFinset := by
  induction xs with
  | nil => simp [greedy]
  | cons a xs ih =>
    simpa only [List.toFinset_cons, greedy] using (show
      (if ∀ f ∈ greedy ends xs, Disjoint (ends a) (ends f) then insert a (greedy ends xs)
       else greedy ends xs) ⊆ insert a xs.toFinset from by
      split
      · exact Finset.insert_subset_insert a ih
      · exact ih.trans (Finset.subset_insert _ _))

theorem greedy_matching (ends : E → Finset V) (xs : List E) :
    IsMatching ends (greedy ends xs) := by
  induction xs with
  | nil => simp [greedy, IsMatching]
  | cons a xs ih =>
    simp only [greedy]
    split
    next h =>
      intro e he f hf hne
      by_cases hea : e = a
      · subst e
        exact h f ((Finset.mem_insert.mp hf).resolve_left (Ne.symm hne))
      · have he' := (Finset.mem_insert.mp he).resolve_left hea
        rcases Finset.mem_insert.mp hf with hfa | hf'
        · subst f
          exact (h e he').symm
        · exact ih e he' f hf' hne
    next => exact ih

/-- Every rejected edge meets an accepted edge processed no later. -/
theorem greedy_blocks (ends : E → Finset V) (band : E → ℕ) (xs : List E)
    (hsorted : xs.Pairwise (fun e f => band e ≤ band f)) :
    ∀ e ∈ xs, e ∉ greedy ends xs →
      ∃ f ∈ greedy ends xs, band e ≤ band f ∧ ¬Disjoint (ends e) (ends f) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hsorted
    intro e he hn
    simp only [greedy] at hn ⊢
    by_cases h : ∀ f ∈ greedy ends xs, Disjoint (ends a) (ends f)
    · simp only [if_pos h] at hn ⊢

      have hnea : e ≠ a := fun heq => hn (heq ▸ Finset.mem_insert_self _ _)
      have hnt : e ∉ greedy ends xs := fun hes => hn (Finset.mem_insert_of_mem hes)
      rcases List.mem_cons.mp he with rfl | he
      · exact (hnea rfl).elim
      · obtain ⟨f,hf,hb,hd⟩ := ih ht e he hnt
        exact ⟨f, Finset.mem_insert_of_mem hf, hb, hd⟩
    · simp only [if_neg h] at hn ⊢
      rcases List.mem_cons.mp he with rfl | he
      · push Not at h
        obtain ⟨f,hf,hd⟩ := h
        exact ⟨f,hf,ha f (List.mem_toFinset.mp (greedy_sub ends xs hf)),hd⟩
      · exact ih ht e he hn

omit [DecidableEq V] in
/-- There are at most two neighbors of an edge in one band matching. -/
theorem count_incident (ends : E → Finset V) (s : Finset E) (f : E)
    (hm : IsMatching ends s) (htwo : (ends f).card ≤ 2)
    (h : ∀ e ∈ s, ¬Disjoint (ends e) (ends f)) : s.card ≤ 2 := by
  classical
  choose pick hp using fun (e : E) (he : e ∈ s) => Finset.not_disjoint_iff.mp (h e he)
  let assign : s → ends f := fun e => ⟨pick e e.property, (hp e e.property).2⟩
  apply le_trans (Finset.card_le_card_of_injective (f := assign) _) htwo
  intro e e' heq
  apply Subtype.ext
  by_contra hne
  have hEq : pick e e.property = pick e' e'.property := congrArg Subtype.val heq
  exact (Finset.disjoint_left.mp (hm e e.property e' e'.property hne))
    (hp e e.property).1 (hEq ▸ (hp e' e'.property).1)

/-- Sum of the losses from any number of successively lighter bands. -/
theorem inverse_geometric (b : ℝ) (hb : 1 < b) (n : ℕ) :
    (∑ j ∈ Finset.range n, 1/b^(n-j)) ≤ 1/(b-1) := by
  have hb0 : 0 < b := by linarith
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hr : (∑ j ∈ Finset.range n, 1/b^(n+1-j)) =
        (∑ j ∈ Finset.range n, 1/b^(n-j))/b := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have H := Finset.mem_range.mp hj
      rw [show n+1-j = (n-j)+1 by omega, pow_succ, div_div]
    simp only [Nat.add_sub_cancel_left, pow_one, hr]
    calc
      _ ≤ (1/(b-1))/b + 1/b := by gcongr
      _ = 1/(b-1) := by field_simp [ne_of_gt hb0, ne_of_gt (sub_pos.mpr hb)]; ring



omit [DecidableEq V] in
/-- The weight of any collection of lower-band edges charged to a
single intersecting accepted edge. -/
theorem single_blocker_weight (ends : E → Finset V) (band : E → ℕ) (w : E → ℝ)
    (b : ℝ) (hb : 1 < b) (s : Finset E) (f : E) (hf : 0 ≤ w f)
    (htwo : (ends f).card ≤ 2)
    (hmatch : ∀ j, IsMatching ends (s.filter (fun e => band e = j)))
    (hinter : ∀ e ∈ s, ¬Disjoint (ends e) (ends f))
    (hlow : ∀ e ∈ s, band e < band f)
    (hsep : ∀ e ∈ s, w e ≤ w f * (1/b^(band f-band e))) :
    ∑ e ∈ s, w e ≤ (2*w f) * (1/(b-1)) := by
  classical
  have hb0 : 0 < b := by linarith
  calc
    ∑ e ∈ s, w e = ∑ j ∈ range (band f), ∑ e ∈ s with band e=j, w e :=
      (sum_fiberwise_of_maps_to (fun e he => mem_range.mpr (hlow e he)) w).symm
    _ ≤ ∑ j ∈ range (band f), (2*w f)*(1/b^(band f-j)) := by
      apply sum_le_sum
      intro j hj
      let sj := s.filter (fun e => band e = j)
      have hc := count_incident ends sj f (hmatch j) htwo (fun e he => hinter e (mem_filter.mp he).1)
      have hc' : (sj.card : ℝ) ≤ 2 := by exact_mod_cast hc
      have hn : 0 ≤ w f*(1/b^(band f-j)) := by positivity
      calc
        ∑ e ∈ sj, w e ≤ ∑ _e ∈ sj, w f*(1/b^(band f-j)) := by
          apply sum_le_sum
          intro e he
          obtain ⟨hs,hj⟩ := mem_filter.mp he
          simpa only [hj] using hsep e hs
        _ = (sj.card : ℝ)*(w f*(1/b^(band f-j))) := by simp
        _ ≤ 2*(w f*(1/b^(band f-j))) := mul_le_mul_of_nonneg_right hc' hn
        _ = _ := by ring
    _ = (2*w f) * ∑ j ∈ range (band f), 1/b^(band f-j) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_geometric b hb _) (by positivity)

/-- The actual decreasing-order greedy merge loses at most 2/(b-1)
times its output weight. This theorem assumes separation only for
edges in the supplied list, and uses no disjointness across blocks. -/
theorem merge_weight_bound (ends : E → Finset V) (band : E → ℕ) (w : E → ℝ)
    (b : ℝ) (hb : 1 < b) (xs : List E)
    (hsorted : xs.Pairwise (fun e f => band e ≤ band f))
    (hnonneg : ∀ f ∈ xs.toFinset, 0 ≤ w f)
    (htwo : ∀ f ∈ xs.toFinset, (ends f).card ≤ 2)
    (hmatch : ∀ j, IsMatching ends (xs.toFinset.filter (fun e => band e = j)))
    (hsep : ∀ e ∈ xs.toFinset, ∀ f ∈ xs.toFinset, band e < band f →
      w e ≤ w f * (1/b^(band f-band e))) :
    (∑ e ∈ xs.toFinset \ greedy ends xs, w e) ≤
      (2/(b-1)) * ∑ f ∈ greedy ends xs, w f := by
  classical
  let S := greedy ends xs
  let R := xs.toFinset \ S
  have hsub : S ⊆ xs.toFinset := greedy_sub ends xs
  have hblocking : ∀ e ∈ R, ∃ f ∈ S, band e < band f ∧ ¬Disjoint (ends e) (ends f) := by
    intro e he
    have ⟨heA,heS⟩ := mem_sdiff.mp he
    obtain ⟨f,hf,horder,hconf⟩ := greedy_blocks ends band xs hsorted e (List.mem_toFinset.mp heA) heS
    refine ⟨f,hf,lt_of_le_of_ne horder ?_,hconf⟩
    intro heq
    have hef : e ≠ f := fun heq' => heS (heq' ▸ hf)
    exact hconf (hmatch (band f) e (mem_filter.mpr ⟨heA,heq⟩)
      f (mem_filter.mpr ⟨hsub hf,rfl⟩) hef)
  let owner (e : E) := if he : e ∈ R then (hblocking e he).choose else e
  have howner (e : E) (he : e ∈ R) :
      owner e ∈ S ∧ band e < band (owner e) ∧ ¬Disjoint (ends e) (ends (owner e)) := by
    simpa [owner,he] using (hblocking e he).choose_spec
  change (∑ e ∈ R, w e) ≤ (2/(b-1)) * ∑ f ∈ S, w f
  rw [← sum_fiberwise_of_maps_to (fun e he => (howner e he).1) w, mul_sum]
  apply sum_le_sum
  intro f hf
  let sf := R.filter (fun e => owner e = f)
  have hinfo (e : E) (he : e ∈ sf) :
      e ∈ xs.toFinset ∧ band e < band f ∧ ¬Disjoint (ends e) (ends f) := by
    obtain ⟨heR,heq⟩ := mem_filter.mp he
    refine ⟨(mem_sdiff.mp heR).1, ?_⟩
    simpa only [← heq] using (howner e heR).2
  have hm (j : ℕ) : IsMatching ends (sf.filter (fun e => band e = j)) := by
    intro e he g hg heg
    have liftMem (i : E) (hi : i ∈ sf.filter (fun e => band e = j)) :
        i ∈ xs.toFinset.filter (fun e => band e = j) :=
      mem_filter.mpr ⟨(hinfo i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    exact hmatch j e (liftMem e he) g (liftMem g hg) heg
  calc
    (∑ e ∈ sf, w e) ≤ (2*w f)*(1/(b-1)) :=
      single_blocker_weight ends band w b hb sf f (hnonneg f (hsub hf))
        (htwo f (hsub hf)) hm (fun e he => (hinfo e he).2.2)
        (fun e he => (hinfo e he).2.1)
        (fun e he => hsep e (hinfo e he).1 f (hsub hf) (hinfo e he).2.1)
    _ = _ := by ring

end MatchingPTAS.WeightMerge
