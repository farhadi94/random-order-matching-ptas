import MatchingPTAS.ResourceSerialReductionRegisters
import MatchingPTAS.ResourceSerialCursor

/-! The sign is carried on a separate wire. This gives the canonical
integer numerator and positive denominator also when the signed word is zero. -/
namespace MatchingPTAS.Resources.Serial

def reduceSigned {w : ℕ} (x : Bool × Word w) (d : Word w) :
    WithGates ((Bool × Word w) × Word w) :=
  let p := registerNormalize x.2 d
  ⟨((x.1,p.result.1),p.result.2),p.gates⟩

theorem reduce_signed {w : ℕ} (x : Bool × Word w) (d : Word w) (hd : 0 < val d) :
    let r := (termValue x : ℚ) / val d
    let z := reduceSigned x d
    termValue z.result.1 = r.num ∧ val z.result.2 = r.den ∧
      z.gates ≤ (2*w+1)*(6*w+w*(6*(w+1)))+2*(w*(6*(w+1))) := by
  let p := normalizeWords x.2 d
  let q := (val x.2 : ℚ) / val d
  obtain ⟨hn,he,hg⟩ := normalize_words x.2 d hd
  have nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr (by dsimp [q]; positivity)
  have num : (val p.result.1 : ℤ) = q.num := by
    change val p.result.1 = q.num.natAbs at hn
    rw [hn, Int.natAbs_of_nonneg nonneg]
  rcases x with ⟨s,a⟩
  cases s <;> simp only [reduceSigned, register_normalize, termValue, Bool.false_eq_true,
    if_false, if_true, Int.cast_neg, Int.cast_natCast, neg_div, Rat.neg_num, Rat.neg_den] <;>
    exact ⟨by simpa [p,q] using num, he, hg⟩

end MatchingPTAS.Resources.Serial
