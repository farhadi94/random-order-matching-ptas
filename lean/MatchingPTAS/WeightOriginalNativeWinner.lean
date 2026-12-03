import MatchingPTAS.WeightOriginalPackedWinner
import Mathlib.Data.Nat.Size

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n b v:ℕ}

/-- Intrinsic binary strings give a reference semantics that is independent
of any ambient upper bound. The physical implementation below can instead
read operands in the width observed by the stream. -/
def nativeDigits (r:Record n) : OriginalDigits :=
  storedDigits (max r.weight.num.natAbs.bits.length r.weight.den.bits.length) r

theorem native_digits (r:Record n) : (nativeDigits r).Correct r:=by
  apply stored_digits
  simp only [Nat.size_eq_bits_len];exact
    ⟨Nat.size_le.mp (le_max_left ..),Nat.size_le.mp (le_max_right ..)⟩

theorem native_digit_width (r:Record n) (H:ℕ) (fit:recordBound H r): (nativeDigits r).width≤H:=by
  change max _ _≤_;simp only [Nat.size_eq_bits_len]
  exact max_le (Nat.size_le.mpr fit.1) (Nat.size_le.mpr fit.2)

def nativeOriginalScore (ids:n≤2^v) (rows:List (Record n)) (ls:List (List (Edge n))) :=
  packedOriginalScore ids nativeDigits rows ls

theorem packed_score_output (ids:n≤2^v) (rows:List (Record n)) (ls:List (List (Edge n)))
    (a c:Record n→OriginalDigits) (P Q:ℕ) (ap:∀r∈rows,(a r).width≤P) (aq:∀r∈rows,(a r).Correct r)
    (cp:∀r∈rows,(c r).width≤Q) (cq:∀r∈rows,(c r).Correct r) :
    (packedOriginalScore ids a rows ls).run.result=(packedOriginalScore ids c rows ls).run.result:=by
  simp only [packedOriginalScore]
  rw [(probe_fields a rows P ap aq).1, (probe_fields c rows Q cp cq).1]

theorem packed_native_output (ids:n≤2^v) (rows:List (Record n)) (ls:List (List (Edge n))) (H:ℕ)
    (fit:∀r∈rows,recordBound H r) :
    (packedOriginalScore ids (storedDigits H) rows ls).run.result=(nativeOriginalScore ids rows ls).run.result:=
  packed_score_output ids rows ls _ _ H H (fun _ _=>le_rfl) (fun r mem=>stored_digits H r (fit r mem))
    (fun r h=>native_digit_width r H (fit r h)) (fun r _=>native_digits r)

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)
theorem observed_true_score (ids:n≤2^v) (hn:0<n) (rows:List (Record n)) (H:ℕ)
    (fit:∀r∈rows,recordBound H r) :
    let candidates:=a.candidateRows ids
    let z:=packedOriginalScore ids (storedDigits H) rows candidates
    z.run.result=(nativeOriginalScore ids rows candidates).run.result ∧
    z.run.result=(a.trueResult ids rows).result ∧
    z.run.gates≤(a.trueResult ids rows).gates+rows.length*(H*(2*(H+2)+3)) ∧
    z.peak≤32*(1+n*(H+2))+6*v+64:=
  ⟨packed_native_output ids rows _ H fit, a.packed_true_winner ids hn H _ rows
    (fun _ _=>le_rfl) (fun r h=>stored_digits H r (fit r h))⟩
end ReportArrays
end MatchingPTAS.WeightBlocks
