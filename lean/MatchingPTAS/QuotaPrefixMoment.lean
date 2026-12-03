import MatchingPTAS.QuotaSequence
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Costs of the fixed comparison edges lost over the entire training
prefix. Successive windows sample only from the remaining records. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset PrefixOrders
variable {α : Type*} [DecidableEq α]

private theorem fixed_order_mean (S : Finset α) (f : List α→ℝ) (x : ℝ)
    (h : ∀q∈orders S,f q=x) : orderMean S f=x := by
  unfold orderMean
  rw [sum_congr rfl h]
  simp [card_orders,Nat.factorial_ne_zero]

theorem mark_products (S : Finset α) (p : ℝ) (f g : α→ℝ) :
    (∑U∈S.powerset,markMass p S U*((∏u∈U,f u)*(∏u∈S\U,g u)))=
      ∏u∈S,(p*f u+(1-p)*g u) := by
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro U hu
  have subset:=mem_powerset.mp hu
  simp only [prod_mul_distrib,prod_const,card_sdiff_of_subset subset,markMass]
  ring

def chanceThrough : List ℝ→ℝ
  | []=>0
  | p::ps=>p+(1-p)*chanceThrough ps

theorem chanceThrough_unit (ps : List ℝ) (valid : ∀p∈ps,0≤p ∧ p≤1) :
    0≤chanceThrough ps ∧ chanceThrough ps≤1 ∧ chanceThrough ps≤ps.sum := by
  induction ps with
  | nil=>norm_num [chanceThrough]
  | cons p ps ih=>
    have hp:=valid p (by simp)
    obtain ⟨a,b,c⟩:=ih (fun q h=>valid q (by simp [h]))
    have x:=mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hp.2)
    have y:=mul_nonneg hp.1 a
    simp only [chanceThrough,List.sum_cons]
    exact ⟨add_nonneg hp.1 (mul_nonneg (sub_nonneg.mpr hp.2) a),by linarith,by nlinarith only [y,c]⟩

def addPrefix (w : α→ℝ) (x : ℝ) (q : List α) := x*∏u∈q.toFinset,w u

theorem prefix_product (ps : List ℝ) (S : Finset α) (w : α→ℝ) (x : ℝ) :
    markedRun (addPrefix w) (fun acc _=>acc) (ps.map (fun p _=>p)) x S=
      x*∏u∈S,(1+chanceThrough ps*(w u-1)) := by
  induction ps generalizing x S with
  | nil=>simpa [chanceThrough,markedRun] using fixed_order_mean S (fun _=>x) x (by simp)
  | cons p ps ih=>
    simp only [List.map_cons,markedRun]
    let g:=fun u=>1+chanceThrough ps*(w u-1)
    have eq (U : Finset α) : orderMean U (fun a=>markedRun (addPrefix w) (fun acc _=>acc)
        (ps.map (fun t _=>t)) (addPrefix w x a) (S\U))=x*((∏u∈U,w u)*(∏u∈S\U,g u)) := by
      apply fixed_order_mean
      intro q h
      rw [ih];simp only [addPrefix,order_set h,g];ring
    simp_rw [eq]
    calc
      _ = x*∑U∈S.powerset,markMass p S U*((∏u∈U,w u)*(∏u∈S\U,g u)) := by
        rw [mul_sum];apply sum_congr rfl;intro U _;ring
      _ = _ := by
        rw [mark_products];congr 1;apply prod_congr rfl;intro u _;dsimp [g,chanceThrough];ring

theorem comparator_moment (ps : List ℝ) (S A : Finset α) :
    let w:=fun u=>if u∈A then (2:ℝ) else 1
    orderMean S (windowRun (addPrefix w) (fun acc _=>acc) (ps.map (fun p _=>p)) 1)=
      (1+chanceThrough ps)^(S∩A).card := by
  intro w
  rw [window_run_law,prefix_product,one_mul]
  have each (u : α) : 1+chanceThrough ps*(w u-1)=if u∈A then 1+chanceThrough ps else 1 := by
    by_cases h : u∈A <;> norm_num [w,h]
  simp_rw [each,←prod_filter]
  have eq : S.filter (fun u=>u∈A)=S∩A := by ext;simp
  simp [eq]

end MatchingPTAS.Resources
