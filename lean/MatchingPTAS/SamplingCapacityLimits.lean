import MatchingPTAS.SamplingCapacityGrowth
import MatchingPTAS.CausalColorOrder

noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength OuterCut
open scoped Classical
variable {W : ℕ} {τ : ℚ} (t : TuningInput W τ)

def TuningInput.slotLimit (I r : ℕ) (j : Fin (numSlots (outerRounds t.gain) I W τ)) : ℕ :=
  let v:=coords j
  if v.2.1.val=0 then 0 else (t.innerAt I v.1 (v.2.1.val-1)).archive*r

theorem TuningInput.limit_at (I r : ℕ) (o : Fin (outerRounds t.gain)) (s : Fin (I+1)) (p : Fin (priceSlots W τ)) :
    t.slotLimit I r (slotID o s p)=if s.val=0 then 0 else (t.innerAt I o (s.val-1)).archive*r := by
  let q : PriceRound.Test W (τ:ℝ):=finProdFinEquiv.symm p
  have eq : priceID q=p:=finProdFinEquiv.apply_symm_apply p
  rw [←eq,TuningInput.slotLimit,coords_slot]

theorem TuningInput.slot_limit_fits (I n r : ℕ) (small : r≤n) (j : Fin (numSlots (outerRounds t.gain) I W τ)) :
    t.slotLimit I r j<t.capacity I n := by
  obtain ⟨o,s,p,e⟩ : ∃(o : Fin (outerRounds t.gain))(s : Fin (I+1))(p : Fin (priceSlots W τ)),j=slotID o s p:=
    ⟨_,_,_,(slot_reassemble j).symm⟩
  rw [e,t.limit_at]
  induction s using Fin.cases with
  | zero=>simp [TuningInput.capacity]
  | succ i=>simpa using (t.capacity_inner I n r o i small).2

theorem TuningInput.incoming_fits (I n r cap : ℕ) (small : r≤n) (G : GraphInput n)
    (B : Vector (Box (Record n) cap) (numSlots (outerRounds t.gain) I W τ))
    (v : Record n→Vector Bool (numSlots (outerRounds t.gain) I W τ)) (U : Finset (Record n))
    (orig : ∀j,slotRecords B v U j⊆G.records) (bounded : ∀j,(slotRecords B v U j).card≤t.slotLimit I r j)
    (j : Fin (numSlots (outerRounds t.gain) I W τ)) :
    let g:=startSlot (priceSlots W τ) j
    (tagged B v g.val U).card<t.capacity I n := by
  intro g
  let y:=coords j
  have e:=t.remaining_sparse I n r cap B v U G y.1 y.2.1 orig
    (fun o p _=>Nat.eq_zero_of_le_zero (by simpa only [t.limit_at,Fin.val_zero,if_true] using bounded (slotID o (0:Fin (I+1)) p)))
    (fun o i p _=>by have h:=bounded (slotID o i.succ p);rw [t.limit_at] at h;simpa using h)
  have grp : g.val=epoch y.1 y.2.1*priceSlots W τ:=by
    have p:=chronological_groups (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) y.1 y.2.1 (priceID y.2.2)
    rw [show slotID y.1 y.2.1 (priceID y.2.2)=j from slot_reassemble j] at p
    exact congrArg Fin.val p
  rw [grp]
  apply lt_of_le_of_lt e
  generalize y.1=o
  generalize y.2.1=s
  induction s using Fin.cases with
  | zero=>
    change t.outerFactor I o*r<t.capacity I n
    exact (Nat.mul_le_mul_right r (Nat.le_succ _)).trans_lt (t.capacity_outer I n r o small)
  | succ i=>
    change t.innerFactor I o i*r<t.capacity I n
    exact (Nat.mul_le_mul_right r (Nat.le_succ _)).trans_lt (t.capacity_inner I n r o i small).1

end MatchingPTAS.CausalCall
