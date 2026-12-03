import MatchingPTAS.QuotaMarking

/-! Equivalence of the stream quota and independent marks for any statistic
of both ordered batches, including all subsequent computation. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset PrefixOrders
variable {α ι : Type*} [DecidableEq α]

private theorem mean_sum (S : Finset α) (I : Finset ι) (f : ι → List α → ℝ) :
    orderMean S (fun q => ∑ i∈I,f i q) = ∑ i∈I,orderMean S (f i) := by
  unfold orderMean
  rw [Finset.sum_comm,Finset.sum_div]

private theorem mean_scale (S : Finset α) (v : ℝ) (f : List α → ℝ) :
    orderMean S (fun q => v*f q) = v*orderMean S f := by
  unfold orderMean
  rw [← Finset.mul_sum,mul_div_assoc]

private theorem bin_sum (p : ℝ) (N k : ℕ) (I : Finset ι) (f : ι → ℕ → ℝ) :
    binomialMean p N k (fun q => ∑ i∈I,f i q) = ∑ i∈I,binomialMean p N k (f i) := by
  induction N generalizing k with
  | zero => rfl
  | succ N ih => simp only [binomialMean,ih,Finset.mul_sum,Finset.sum_add_distrib]

private theorem bin_scale (p v : ℝ) (N k : ℕ) (f : ℕ → ℝ) :
    binomialMean p N k (fun q => v*f q) = v*binomialMean p N k f := by
  induction N generalizing k with
  | zero => rfl
  | succ N ih => simp only [binomialMean,ih];ring

private def atom (z : List α × List α) (x y : List α) : ℝ :=
  if x=z.1 ∧ y=z.2 then 1 else 0

private def pairSupport (S : Finset α) : Finset (List α × List α) :=
  let L := S.powerset.biUnion orders
  L ×ˢ L

private theorem pair_mem {S : Finset α} {x y : List α} (h : x++y∈orders S) : (x,y)∈pairSupport S := by
  obtain ⟨hx,hy,_⟩ := List.nodup_append.mp (order_nodup h)
  have eq := order_set h
  rw [List.toFinset_append] at eq
  apply Finset.mem_product.mpr
  exact ⟨mem_biUnion.mpr ⟨x.toFinset,mem_powerset.mpr (eq ▸ subset_union_left),order_of hx rfl⟩,
    mem_biUnion.mpr ⟨y.toFinset,mem_powerset.mpr (eq ▸ subset_union_right),order_of hy rfl⟩⟩

private theorem expand_on {S : Finset α} {x y : List α} (f : List α → List α → ℝ) (h : x++y∈orders S) :
    f x y = ∑ z∈pairSupport S, f z.1 z.2 * atom z x y := by
  rw [Finset.sum_eq_single (x,y)]
  · simp [atom]
  · intro z hz hn
    have ne : ¬(x=z.1 ∧ y=z.2) := fun eq => hn (Prod.ext eq.1.symm eq.2.symm)
    simp [atom,ne]
  · exact fun hn => False.elim (hn (pair_mem h))

theorem quota_split_law (S : Finset α) (p : ℝ) (f : List α → List α → ℝ) :
    binomialMean p S.card 0 (fun N => orderMean S (fun q => f (q.take N) (q.drop N))) =
    markedOrders p S f := by
  classical
  let Z := pairSupport S
  let expand := fun x y => ∑ z∈Z,f z.1 z.2*atom z x y
  have physical (N : ℕ) : orderMean S (fun q => f (q.take N) (q.drop N)) =
      orderMean S (fun q => expand (q.take N) (q.drop N)) := by
    unfold orderMean
    congr 1
    exact sum_congr rfl (fun q hq => expand_on f (by rwa [List.take_append_drop]))
  have independent : markedOrders p S f = markedOrders p S expand := by
    unfold markedOrders
    apply Finset.sum_congr rfl
    intro U hu
    congr 1
    unfold orderMean
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    apply congrArg (fun a : ℝ => a/((S \ U).card.factorial:ℝ))
    exact Finset.sum_congr rfl (fun y hy => expand_on f ((orders_of_split S U (mem_powerset.mp hu) x y).mp ⟨hx,hy⟩).1)
  simp_rw [physical]
  rw [independent]
  simp only [expand,mean_sum,mean_scale,bin_sum,bin_scale]
  unfold markedOrders
  simp only [expand,mean_sum,mean_scale,Finset.mul_sum]
  rw [Finset.sum_comm (s:=S.powerset) (t:=Z)]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = f z.1 z.2 * markedOrders p S (atom z) := by
      congr 1
      exact (quota_split_atom S p z.1 z.2).trans (marked_split_atom S p z.1 z.2).symm
    _ = _ := by
      unfold markedOrders
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U _
      ring

end MatchingPTAS.Resources
