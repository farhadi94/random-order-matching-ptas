import MatchingPTAS.ClockPrefixOrder
import Mathlib.Algebra.BigOperators.Fin

/-! A single physical benchmark controls labels consumed in all early
training stages. The cutoff count depends only on the grid, and the stream
conditional on that grid is the original uniform record permutation. -/
namespace MatchingPTAS.ClockPrefix
open Finset Concentration UnknownLength ArrivalOrder PrefixOrders
variable {n K : ℕ}

private theorem nodup_sum {α : Type*} [DecidableEq α] (f : α → ℝ) (q : List α)
    (h : q.Nodup) : ∑ a ∈ q.toFinset, f a=(q.map f).sum := by
  induction q with
  | nil => simp
  | cons x q ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    simp [List.toFinset_cons,hn,ih ht]

/-- Prefix loss in the actual list of physical records, with no
independent resampling of a comparator's labels. -/
theorem physical_clock_loss (G : GraphInput n) (P : Finset (Edge n)) (hp : Feasible G.edges P)
    (b : ℕ) (W η : ℝ) (hW : 0 < W) (hw : ∀ e ∈ G.edges, (G.w e:ℝ) ≤ W)
    (early : ((univ.filter (fun t : Fin (K+1) => t.val<b)).card:ℝ)/(K+1) ≤ η)
    (π : Equiv.Perm (Fin G.records.card)) :
    productMean (fun _ => clockLaw K) (fun z =>
      if 3*η*(weight G.w P:ℝ) ≤
        ∑ x ∈ ((streamList G (streamOrder z π)).take (cutLength z b)).toFinset, recordWeight P x
      then (1:ℝ) else 0) ≤ Real.exp (-(η*(weight G.w P:ℝ)/W)) := by
  classical
  let r (i : Fin G.records.card) := recordWeight P (recordAt G i).val
  let S := univ.filter (fun t : Fin (K+1) => t.val<b)
  have cap (i : Fin G.records.card) : 0 ≤ r i ∧ r i ≤ W := by
    let x := recordAt G i
    obtain ⟨he,hwe⟩ := (G.mem_records x.val).mp x.property
    change 0 ≤ recordWeight P x.val ∧ recordWeight P x.val ≤ W
    unfold recordWeight; split
    · exact ⟨by exact_mod_cast x.val.positive.le,by rw [hwe]; exact hw _ he⟩
    · exact ⟨le_refl _,hW.le⟩
  have total : ∑ i, r i = (weight G.w P:ℝ) := calc
    _ = ∑ x : ↥G.records, recordWeight P x.val := Equiv.sum_comp (recordAt G) _
    _ = ∑ x ∈ G.records, recordWeight P x := sum_coe_sort _ _
    _ = _ := by rw [recordWeight_sum G P _ Subset.rfl,edgeSet_records,inter_eq_left.mpr hp.1]
  have phys (z : Fin G.records.card → Fin (K+1)) :
      (∑ x ∈ ((streamList G (streamOrder z π)).take (cutLength z b)).toFinset, recordWeight P x) =
      marked S r (labelClocks z π) := by
    let σ := streamOrder z π
    have hn : (streamList G σ).Nodup := order_nodup (S:=G.records) (list_mem_orders G σ)
    rw [nodup_sum _ _ (hn.sublist (List.take_sublist _ _)),List.map_take,streamList,List.map_ofFn,
      List.sum_take_ofFn,sum_filter,marked_sorted]
    rfl
  have h := early_labels_tail π S r W η hW cap early
  simpa only [total,phys] using h

/-- The fair relabeling permutation is part of the coupling, rather than a
hypothesis on the actual order. The bound holds in its joint law with the
independent clock grid. -/
theorem uniform_training_confidence (G : GraphInput n) (P : Finset (Edge n)) (hp : Feasible G.edges P)
    (b : ℕ) (W η : ℝ) (hW : 0 < W) (hw : ∀ e ∈ G.edges, (G.w e:ℝ) ≤ W)
    (early : ((univ.filter (fun t : Fin (K+1) => t.val<b)).card:ℝ)/(K+1) ≤ η) :
    (∀ z : Fin G.records.card → Fin (K+1),
      ((PMF.uniformOfFintype (Equiv.Perm (Fin G.records.card))).map (streamOrder z)).map (streamList G)
        =G.uniformOrder) ∧
    (∑ π : Equiv.Perm (Fin G.records.card), productMean (fun _ => clockLaw K) (fun z =>
      if 3*η*(weight G.w P:ℝ) ≤
        ∑ x ∈ ((streamList G (streamOrder z π)).take (cutLength z b)).toFinset, recordWeight P x
      then (1:ℝ) else 0))/Fintype.card (Equiv.Perm (Fin G.records.card))
        ≤ Real.exp (-(η*(weight G.w P:ℝ)/W)) := by
  refine ⟨fun z => coupled_record_order G z,?_⟩
  have h := sum_le_sum (s:=univ) (fun π _ => physical_clock_loss G P hp b W η hW hw early π)
  simp only [sum_const,nsmul_eq_mul,card_univ] at h
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (Equiv.Perm (Fin G.records.card)):ℝ))).mpr
  simpa only [mul_comm] using h

end MatchingPTAS.ClockPrefix
