import MatchingPTAS.WeightOriginalWinnerPeak
import MatchingPTAS.WeightResidentFieldTap

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n b v:ℕ}

def packedOriginalScore (ids:n≤2^v) (fields:Record n→OriginalDigits) (rows:List (Record n))
    (candidates:List (List (Edge n))) : GateSpace (Option (List (Edge n))) :=
  let pr:=probeFields fields rows
  let win:=candidates.reverse.foldl (originalVisit ids rows (val pr.run.result.word)) ⟨⟨none,0⟩,0⟩
  ⟨⟨win.run.result,pr.run.gates+win.run.gates⟩,max pr.peak win.peak⟩

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

theorem packed_true_winner (ids:n≤2^v) (hn:0<n) (B:ℕ) (fields:Record n→OriginalDigits) (rows:List (Record n))
    (fits:∀x∈rows,(fields x).width≤B) (words:∀x∈rows,(fields x).Correct x) :
    let z:=packedOriginalScore ids fields rows (a.candidateRows ids)
    z.run.result=(a.trueResult ids rows).result ∧
    z.run.gates≤(a.trueResult ids rows).gates+rows.length*(B*(2*(B+2)+3)) ∧
    z.peak≤32*(1+n*(B+2))+6*v+64:=by
  let s:=savedPrecision rows
  let pr:=probeFields fields rows
  let w:=val s.result.word
  let jobs:=(a.candidateRows ids).reverse
  let eval:=jobs.foldl (originalVisit ids rows w) ⟨⟨none,0⟩,0⟩
  let old:=jobs.foldl (visitCandidate (trueScore ids rows w)) ⟨none,0⟩
  have fit (r)(h:r∈rows):recordBound B r:=by
    have lim:=Nat.pow_le_pow_right (by decide:0<2) (fits r h)
    exact ⟨(words r h).1 ▸ (val_lt (fields r).num).trans_le lim,(words r h).2 ▸ (val_lt (fields r).den).trans_le lim⟩
  have ⟨same,count,header⟩:=probe_fields fields rows B fits words
  have ⟨out,cost⟩:=run_original_visits ids rows w hn jobs
    (fun es mem=>a.candidate_length ids es (List.mem_reverse.mp mem)) ⟨⟨none,0⟩,0⟩ (by simp) (Nat.zero_le _)
  change pr.run.result=s.result at same
  change pr.run.gates≤s.gates+_ at count
  change eval.run=old at out
  change eval.peak≤_ at cost
  change pr.peak≤_ at header
  dsimp only [packedOriginalScore,trueResult]
  change _ ∧ _ ∧ _
  rw [show (probeFields fields rows).run.result=_ from same]
  change eval.run.result=old.result ∧ pr.run.gates+eval.run.gates≤s.gates+old.gates+_ ∧ max pr.peak eval.peak≤_
  have digits:w+1≤B+2:=Nat.succ_le_succ (saved_precision rows B fit).2.2.1
  have acc:=Nat.mul_le_mul_left n digits
  have positive:=Nat.le_mul_of_pos_left (B+2) hn
  exact ⟨congrArg WithGates.result out,by rw [out];omega,max_le (by omega) (by omega)⟩

end ReportArrays
end MatchingPTAS.WeightBlocks
