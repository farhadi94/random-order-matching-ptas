import MatchingPTAS.ResourceFairMachine
import MatchingPTAS.ResourceTreeWidth

/-! Fair binary inputs and the bit charge on every prefix of a physical
copy, even when the length guess differs from the length seen so far. -/
noncomputable section
namespace MatchingPTAS.Resources
open CausalCall
variable {n k cap b c w : ℕ}

theorem independent_binary_words (t w : ℕ) :
    (independentFields (fun _ : Fin t=>PMF.uniformOfFintype (Fin w→Fin 2))).map
        (fun words i=>finFunctionFinEquiv (words i))=
      independentFields (fun _ : Fin t=>PMF.uniformOfFintype (Fin (2^w))) := by
  rw [fields_map (fun _ : Fin t=>PMF.uniformOfFintype (Fin w→Fin 2))
    (fun (_ : Fin t) (x : Fin w→Fin 2)=>finFunctionFinEquiv x)]
  simp only [fair_binary_word]

/-- The operational tree at a node draws exactly a fixed-length block of
independent fair binary digits, then discards it before the next node. -/
theorem fair_request_bits {A : Type} {N a d : ℕ} (ha : a≤d) (hd : 0<d) (nx : Bool→CoinPlan A N) (t : ℕ) :
    (CoinPlan.request a d ha hd nx).fairLaw t=
      (independentFields (fun _ : Fin t=>PMF.uniformOfFintype (Fin (wordBits d)→Fin 2))).bind
        (fun bits=>(nx (CoinPlan.fairAnswer a d t (fun j=>finFunctionFinEquiv (bits j)))).fairLaw t) := by
  rw [CoinPlan.fairLaw,←independent_binary_words,PMF.bind_map];rfl

def prefixOps {J X : Type} (p : List (J×ℕ)) (xs : List X) : List (Op J X) :=
  entryOps (advance p).1 ++ oneTrace (advance p).2 xs

theorem prefixOps_length {J X : Type} (p : List (J×ℕ)) (xs : List X) :
    (prefixOps p xs).length≤xs.length+p.length := by
  have aux (pc : ClockPC J) : (oneTrace pc xs).length ≤ xs.length+pc.tail.length := by
    induction xs generalizing pc with
    | nil=>simp [oneTrace]
    | cons x xs ih=>
      have future:=ih (afterOne pc).2
      have conservation:=afterOne_budget pc
      simp only [oneTrace,List.length_cons,List.length_append,entryOps,List.length_map]
      omega
  have rest:=aux (advance p).2
  have first:=advance_budget p
  simp only [prefixOps,List.length_append,entryOps,List.length_map];omega

/-- Charge the real initialization trees and the action tree for every
entered boundary or received record, allowing a different frame at every
operation. The proof holds even for frames chosen adversarially. -/
def onlineBitCharge (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N t : ℕ)
    (plan : List (Window k×ℕ)) (xs : List (Record n)) (before : ℕ→Option (Frame n k cap b)) : ℕ :=
  let ops:=prefixOps plan xs
  (planTree N ss N le_rfl).worstBits t + colors.worstBits t +
    ∑ i : Fin ops.length,(frameAction code guard ops[i.val] (before i.val)).worstBits t

theorem online_prefix_bits (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N t : ℕ)
    (plan : List (Window k×ℕ)) (hp : plan∈(fairQuotas N t ss).support)
    (xs : List (Record n)) (before : ℕ→Option (Frame n k cap b))
    (rates : Bounds code w) (quota : requestsFit ss w) (pub : colors.widthBound w) :
    onlineBitCharge code guard colors ss N t plan xs before ≤
       ((xs.length+ss.length)*(k*cap+k)+c+ss.length*N)*(t*w) := by
  have support:=(CoinPlan.fair_support t (planTree N ss N le_rfl)) hp
  rw [planTree_law] at support
  have len : plan.length=ss.length := by simpa using congrArg List.length (drawnPlan_spec ss N plan support).1
  let ops:=prefixOps plan xs
  have size : ops.length≤xs.length+ss.length:=len ▸ prefixOps_length plan xs
  have accum : (∑i : Fin ops.length,(frameAction code guard ops[i.val] (before i.val)).worstBits t) ≤
      ∑_i : Fin ops.length,(k*cap+k)*(t*w) := by
    apply Finset.sum_le_sum;intro i _
    exact CoinPlan.worstBits_le _ _ _ (frame_action_width code guard rates _ _)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at accum
  have total:=accum.trans (Nat.mul_le_mul_right _ size)
  have init:=CoinPlan.worstBits_le (planTree N ss N le_rfl) t w (plan_width _ _ _ _ quota)
  have rows:=CoinPlan.worstBits_le colors t w pub
  unfold onlineBitCharge
  exact (Nat.add_le_add (Nat.add_le_add init rows) total).trans_eq (by ring)

end MatchingPTAS.Resources
