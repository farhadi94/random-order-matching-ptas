import MatchingPTAS.CausalProgramColors
import MatchingPTAS.CausalCommandPlan

/-! The prefix up through the outer marker includes every completed
inner price group of earlier outer rounds, followed by a mark that
reads no seed or cut of the round it opens. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources CausalCommandPlan
variable {O I W : ℕ} {τ : ℚ}

theorem slot_reassemble (j : Fin (numSlots O I W τ)) :
    slotID (coords j).1 (coords j).2.1 (priceID (coords j).2.2)=j := by
  let pair:=finProdFinEquiv.symm j
  let stage:=finProdFinEquiv.symm pair.1
  let p : PriceRound.Test W (τ:ℝ):=finProdFinEquiv.symm pair.2
  have first : finProdFinEquiv stage=pair.1:=Equiv.apply_symm_apply ..
  have endPair : finProdFinEquiv pair=j:=Equiv.apply_symm_apply ..
  have last : priceID p=pair.2:=Equiv.apply_symm_apply ..
  have out : slotID stage.1 stage.2 (priceID p)=finProdFinEquiv (finProdFinEquiv stage,priceID p) := by
    apply Fin.ext;simp only [slotID,epoch,finProdFinEquiv_apply_val];ring
  change slotID stage.1 stage.2 (priceID p)=j
  rw [out,first,last];exact endPair

theorem slot_before_outer (j : Fin (numSlots O I W τ)) (o : Fin O)
    (early : j.val<o.val*(I+1)*priceSlots W τ) : (coords j).1<o := by
  let d:=priceSlots W τ
  let z:=coords j
  have eq:=congrArg Fin.val (slot_reassemble j)
  change (z.1.val*(I+1)+z.2.1.val)*d+(priceID z.2.2).val=j.val at eq
  rw [Nat.add_mul] at eq
  by_contra! late
  have low:=Nat.mul_le_mul_right d (Nat.mul_le_mul_right (I+1) (show o.val≤z.1.val from late))
  change j.val<o.val*(I+1)*d at early
  omega

theorem grouped_before_outer {k : ℕ} (d : ℕ) (positive : 0<d) (j : Fin k) (q : ℕ)
    (early : (startSlot d j).val<q*d) : j.val<q*d := by
  change j.val/d*d<q*d at early
  apply (Nat.div_lt_iff_lt_mul positive).mp
  by_contra! late
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right d late)) early

def groupOfWindow {k : ℕ} : Window k→Fin k
  | .mark g | .reference g _ | .candidates g _ | .degrees g _ | .close g _ | .freeze g _=>g

theorem command_owner {k : ℕ} (I D : ℕ) (st : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ)
    (g : Fin k) (w : Window k) (present : w∈(commandGroup I D st p t g).map Prod.fst) :
    groupOfWindow w=g := by
  rw [group_projection] at present
  unfold groupWindows at present
  split at present
  · contradiction
  · split at present
    · have := List.mem_singleton.mp present;subst w;rfl
    · simp only [List.mem_append,List.mem_singleton,List.mem_cons,List.mem_nil_iff,or_false] at present
      rcases present with (rfl|tr)|rfl
      · rfl
      · obtain ⟨j,_,hw⟩:=List.mem_flatMap.mp tr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl <;> rfl
      · rfl

end MatchingPTAS.CausalCall
