import MatchingPTAS.WeightOriginalNativeWinner

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n v:ℕ}

def plainOriginalScore (ids:n≤2^v) (rows:List (Record n)) (candidates:List (List (Edge n))) :=
  let precision:=savedPrecision rows
  let score:=ReportArrays.trueScore ids rows (val precision.result.word)
  let champ:=candidates.reverse.foldl (visitCandidate score) ⟨none,0⟩
  (⟨champ.result,precision.gates+champ.gates⟩:WithGates (Option (List (Edge n))))

theorem original_visit_value (ids:n≤2^v) (rows:List (Record n)) (w:ℕ)
    (es:List (List (Edge n))) (start:GateSpace (Option (List (Edge n)))) :
    (es.foldl (originalVisit ids rows w) start).run=
    es.foldl (visitCandidate (ReportArrays.trueScore ids rows w)) start.run:=by
  have one (q:List (Edge n)) :
      (originalSum ids rows w q zeroRatio 0).run=ReportArrays.trueScore ids rows w q:=
    (original_sum ids rows w (zeroRatio.width+q.length*(w+1)+w) q zeroRatio 0 (by omega) (by omega)).1
  induction es generalizing start with
  |nil=>rfl
  |cons x xs ih=>
    rw [List.foldl_cons,List.foldl_cons,ih]
    apply congrArg (xs.foldl _)
    cases h:start.run.result with
    |none=>simp only [originalVisit,visitCandidate,h]
    |some q=>simp only [originalVisit,visitCandidate,h,one]

theorem packed_raw_score (ids:n≤2^v) (H:ℕ) (rows:List (Record n)) (ls:List (List (Edge n)))
    (fit:∀r∈rows,recordBound H r) :
    let z:=packedOriginalScore ids (storedDigits H) rows ls
    z.run.result=(plainOriginalScore ids rows ls).result ∧
    z.run.gates≤(plainOriginalScore ids rows ls).gates+rows.length*(H*(2*(H+2)+3)):=by
  obtain ⟨eq,cost,_⟩:=probe_fields (storedDigits H) rows H (fun _ _=>le_rfl) (fun r h=>stored_digits H r (fit r h))
  let w:=val (savedPrecision rows).result.word
  let jobs:=ls.reverse
  let win:=jobs.foldl (originalVisit ids rows w) ⟨⟨none,0⟩,0⟩
  let spec:=jobs.foldl (visitCandidate (ReportArrays.trueScore ids rows w)) ⟨none,0⟩
  have out:win.run=spec:=original_visit_value ids rows w jobs ⟨⟨none,0⟩,0⟩
  dsimp only [packedOriginalScore,plainOriginalScore];rw [eq]
  change win.run.result=spec.result ∧ _+win.run.gates≤_+spec.gates+_
  rw [out];exact ⟨rfl,by omega⟩

/-- Price erasure is unconditional, even on a malformed candidate table.
The auxiliary maximum is used only to prove equality of returned values. -/
theorem native_raw_score (ids:n≤2^v) (rows:List (Record n)) (ls:List (List (Edge n))) :
    (nativeOriginalScore ids rows ls).run.result=(plainOriginalScore ids rows ls).result:=by
  let H:=rows.toFinset.sup (fun r=>(nativeDigits r).width)
  have fit (r)(hr:r∈rows):recordBound H r:=by
    have bound:(nativeDigits r).width≤H:=Finset.le_sup (f:=fun q=>(nativeDigits q).width) (List.mem_toFinset.mpr hr)
    have high:=Nat.pow_le_pow_right (by decide:0<2) bound
    obtain ⟨a,d⟩:=native_digits r
    exact ⟨a ▸ (val_lt (nativeDigits r).num).trans_le high,d ▸ (val_lt (nativeDigits r).den).trans_le high⟩
  exact (packed_native_output ids rows ls H fit).symm.trans (packed_raw_score ids H rows ls fit).1

theorem packed_score_peak (ids:n≤2^v) (hn:0<n) (H:ℕ) (rows:List (Record n)) (ls:List (List (Edge n)))
    (fit:∀r∈rows,recordBound H r) (legal:∀es∈ls,es.length≤n) :
    (packedOriginalScore ids (storedDigits H) rows ls).peak≤32*(1+n*(H+2))+6*v+64:=by
  obtain ⟨eq,_,work⟩:=probe_fields (storedDigits H) rows H (fun _ _=>le_rfl) (fun r h=>stored_digits H r (fit r h))
  let w:=val (savedPrecision rows).result.word
  have dig:w≤H+1:=(saved_precision rows H fit).2.2.1
  have pop:=Nat.le_mul_of_pos_left (H+2) hn
  have wide:n*(w+1)≤n*(H+2):=Nat.mul_le_mul_left n (Nat.succ_le_succ dig)
  have win:=(run_original_visits ids rows w hn ls.reverse (fun r h=>legal r (List.mem_reverse.mp h))
      ⟨⟨none,0⟩,0⟩ (by simp) (by simp)).2
  dsimp only [packedOriginalScore];rw [eq]
  exact max_le (by omega) (win.trans (by omega))
end MatchingPTAS.WeightBlocks
