import MatchingPTAS.QuotaPrefixMoment
import MatchingPTAS.CausalFixedClocks

/-! Tail bound for the actual original-order quota clock. A fixed set of
comparison records can be charged only when it falls in a training window. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PrefixOrders Resources
variable {n : ℕ} {J : Type}

def compWeight (A : Finset (Record n)) (u : Record n) : ℝ := if u∈A then 2 else 1
def prefixLottery (G : GraphInput n) (A : Finset (Record n)) (ss : List (J×Request)) :=
  G.uniformOrder.bind (fun xs=>(drawPlan G.records.card ss).bind
    (fun p=>clocked (fun (_ : J)=>addPrefix (compWeight A)) (fun x _=>PMF.pure x) p 1 xs))

private theorem order_bound (S : Finset (Record n)) (f g : List (Record n)→ℝ)
    (c : ℝ) (le : ∀q∈orders S,c*f q≤g q) : c*orderMean S f≤orderMean S g := by
  unfold orderMean
  rw [←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right (sum_le_sum le) (by positivity)

private theorem tail_bound (ss : List (J×Request)) (S A : Finset (Record n)) (c x : ℝ) (positive : 0≤x) :
    let rates:=ss.map (fun z=>(requestFraction z.2:ℝ))
    let visit:=fun (_ : J)=>addPrefix (compWeight A)
    let finish:=fun (st : List J×ℝ) (_ : List (Record n))=>if c≤st.2 then (1:ℝ) else 0
    c*markedRun (cellProcessor visit) finish (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,x) S≤
      markedRun (addPrefix (compWeight A)) (fun acc _=>acc) (rates.map (fun p _=>p)) x S := by
  intro rates visit finish
  induction ss generalizing S x with
  | nil=>
    apply order_bound
    intro q _
    change c*(if c≤x then (1:ℝ) else 0)≤x
    split <;> simp_all
  | cons z ss ih=>
    change c*(∑U∈S.powerset,markMass (requestFraction z.2) S U * orderMean U _)≤
      ∑U∈S.powerset,markMass (requestFraction z.2) S U * orderMean U _
    rw [mul_sum]
    apply sum_le_sum
    intro U _
    rw [←mul_assoc,mul_comm c, mul_assoc]
    have hp:=requestFraction_unit z.2
    have nonneg : 0≤markMass (requestFraction z.2:ℝ) S U := by
      unfold markMass
      have z0 : (0:ℝ)≤(requestFraction z.2:ℝ) := by exact_mod_cast hp.1
      have z1 : (0:ℝ)≤1-(requestFraction z.2:ℝ) := sub_nonneg.mpr (by exact_mod_cast hp.2)
      positivity
    apply mul_le_mul_of_nonneg_left _ nonneg
    apply order_bound
    intro q _
    apply ih
    apply mul_nonneg positive
    exact prod_nonneg (fun u _=>by rw [compWeight];split <;> norm_num)

theorem prefix_lottery_bound (G : GraphInput n) (A : Finset (Record n)) (ss : List (J×Request))
    (L : ℕ) (ℓ : ℝ) (short : 2*A.card*(ss.map (fun z=>(requestFraction z.2:ℝ))).sum+2*ℓ≤L) :
    ((prefixLottery G A ss).toOuterMeasure {v|(2:ℝ)^L≤v}).toReal≤Real.exp (-ℓ) := by
  let ps:=ss.map (fun z=>(requestFraction z.2:ℝ))
  let c:ℝ:=2^L
  have law:=arbitrary_clock_observable (fun (_ : J)=>addPrefix (compWeight A))
    (fun (x : ℝ) _=>PMF.pure x) ss 1 G {v|c≤v}
  have pay : (fun (st : List J×ℝ) (_ : List (Record n)) => ((PMF.pure st.2).toOuterMeasure {v|c≤v}).toReal)=
      (fun st _=>if c≤st.2 then 1 else 0) := by
    funext st tail
    by_cases h : c≤st.2 <;> simp [h,PMF.toOuterMeasure_pure_apply]
  rw [pay] at law
  let prob:=((prefixLottery G A ss).toOuterMeasure {v|c≤v}).toReal
  have mark:=tail_bound ss G.records A c 1 zero_le_one
  have moment : c*prob≤(1+chanceThrough ps)^(G.records∩A).card := by
    dsimp only [prob,prefixLottery]
    rw [law]
    apply mark.trans_eq
    rw [←window_run_law]
    rw [show compWeight A=(fun u=>if u∈A then (2:ℝ) else 1) from rfl]
    exact comparator_moment ps G.records A
  have unit:=chanceThrough_unit ps (by
    intro p hp;obtain ⟨z,_,rfl⟩:=List.mem_map.mp hp
    exact ⟨by exact_mod_cast (requestFraction_unit z.2).1,by exact_mod_cast (requestFraction_unit z.2).2⟩)
  have sz : (G.records∩A).card≤A.card := card_le_card inter_subset_right
  have expBound : (1+chanceThrough ps)^(G.records∩A).card ≤ Real.exp ((A.card:ℝ)*ps.sum) := by
    apply (pow_le_pow_right₀ (by linarith only [unit.1] : (1:ℝ)≤1+chanceThrough ps) sz).trans
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith only [unit.1])
    linarith only [unit.2.2,Real.add_one_le_exp ps.sum]
  have log2 : (1:ℝ)/2≤Real.log 2 := by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2);norm_num at h ⊢;linarith
  calc
    _ ≤ Real.exp ((A.card:ℝ)*ps.sum)/c := (le_div_iff₀ (by positivity : 0<c)).mpr
      (by simpa only [mul_comm] using moment.trans expBound)
    _ = Real.exp ((A.card:ℝ)*ps.sum-L*Real.log 2) := by
      simp only [c,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      change 2*(A.card:ℝ)*ps.sum+2*ℓ≤L at short
      nlinarith only [short,mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) L)])

end MatchingPTAS.CausalCall
