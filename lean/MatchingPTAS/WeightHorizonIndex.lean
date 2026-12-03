import MatchingPTAS.WeightHorizonSelect

/-! Scan the binary horizon table at EOF, including the separate branch for an empty stream. -/
namespace MatchingPTAS.UnknownLength
open Resources Resources.Serial LengthGrid

def horizonIndex {w : ℕ} (count : Word w) (get : ℕ → Word w) (rows v : ℕ) : WithGates (Word v) :=
  let empty:=difference (zero w) count
  if empty.result.2 then ⟨zero v,empty.gates⟩ else
    let scan:=scanCompleted get count rows 0 (zero v) 0
    ⟨scan.result,empty.gates+scan.gates⟩

theorem horizon_index {w v : ℕ} (n : ℕ) (f : ℝ) (hf : 1<f)
    (count : Word w) (size : val count≤n*n) (get : ℕ → Word w)
    (values : ∀j<bankSize n f,val (get j)=lengthAt f j) (indices : bankSize n f≤2^v) :
    let p:=horizonIndex count get (bankSize n f) v
    val p.result=(selectedIndex n f hf (val count)).val ∧ p.gates≤6*w+bankSize n f*(6*w+4*v) := by
  intro p
  obtain ⟨test,_,fee⟩:=difference_spec (zero w) count
  have zeroVal : val (zero w)=0:=val_zero _
  by_cases empty : val count=0
  · have done: (difference (zero w) count).result.2=true:=test.mpr (by omega)
    have sel : (selectedIndex n f hf 0).val=0:=by simp [selectedIndex,pickIndex,bankSize]
    simpa only [p,horizonIndex,done,if_true,val_zero,empty,sel,fee,true_and] using
      (Nat.le_add_right (6*w) (bankSize n f*(6*w+4*v)))
  · have more : 0<val count:=Nat.pos_of_ne_zero empty
    have notDone : (difference (zero w) count).result.2=false:=Bool.eq_false_iff.mpr (fun z=>by have h:=test.mp z;omega)
    have choice:=selected_horizon_word (v:=v) n f hf count more size get values indices
    dsimp only [p,horizonIndex];rw [notDone];simp only [Bool.false_eq_true,if_false,fee]
    exact ⟨choice.1,(Nat.add_le_add_left choice.2.le _)⟩

end MatchingPTAS.UnknownLength
