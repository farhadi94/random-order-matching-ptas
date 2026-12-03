import MatchingPTAS.WeightOriginalProbePeak

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n v b:ℕ}

/-- A candidate comparison retains the first full score while computing
the second. The comparator then uses the two attained widths. -/
def originalVisit (ids:n≤2^v) (rows:List (Record n)) (w:ℕ)
    (st:GateSpace (Option (List (Edge n)))) (new:List (Edge n)) : GateSpace (Option (List (Edge n))) :=
  match st.run.result with
  |none=>⟨⟨some new,st.run.gates⟩,st.peak⟩
  |some old=>
    let p:=originalSum ids rows w old zeroRatio 0
    let q:=originalSum ids rows w new zeroRatio 0
    let choose:=measuredCompare p.run.result q.run.result
    ⟨⟨some (if choose.run.result then new else old),st.run.gates+p.run.gates+q.run.gates+choose.run.gates⟩,
      max st.peak (max p.peak (max (2*p.run.result.width+q.peak) choose.peak))⟩

theorem run_original_visits (ids:n≤2^v) (rows:List (Record n)) (w:ℕ) (hn:0<n)
    (jobs:List (List (Edge n))) (good:∀es∈jobs,es.length≤n)
    (start:GateSpace (Option (List (Edge n)))) (kept:∀es∈start.run.result,es.length≤n)
    (room:start.peak≤32*(1+n*(w+1))+6*v+32) :
    let z:=jobs.foldl (originalVisit ids rows w) start
    let score:=ReportArrays.trueScore ids rows w
    z.run=jobs.foldl (visitCandidate score) start.run ∧ z.peak≤32*(1+n*(w+1))+6*v+32:=by
  let U:=1+n*(w+1)
  have wfit:w≤U:=by have mul:=Nat.le_mul_of_pos_left (w+1) hn;unfold U;omega
  let score:=ReportArrays.trueScore ids rows w
  let pay:=fun es=>originalSum ids rows w es zeroRatio 0
  have one (es:List (Edge n)) (len:es.length≤n): (pay es).run=score es ∧
      (pay es).peak≤26*U+6*v+8 ∧ (pay es).run.result.width≤U:=by
    have fit:zeroRatio.width+es.length*(w+1)≤U:=Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _
    obtain ⟨eq,bill⟩:=original_sum ids rows w U es zeroRatio 0 fit wfit
    refine ⟨eq,bill,?_⟩
    change (originalSum ids rows w es zeroRatio 0).run.result.width≤U
    rw [eq,scan_score_width];exact fit
  induction jobs generalizing start with
  | nil=>exact ⟨rfl,room⟩
  | cons new jobs ih=>
    let next:=originalVisit ids rows w start new
    have size:=good new List.mem_cons_self
    have tail:∀es∈jobs,es.length≤n:=fun es h=>good es (List.mem_cons_of_mem _ h)
    have bound:next.run=visitCandidate score start.run new ∧ next.peak≤32*U+6*v+32 ∧
        ∀es∈next.run.result,es.length≤n:=by
      cases h:start.run.result with
      |none=>
        simp only [next,originalVisit,visitCandidate,h]
        exact ⟨trivial,room,by simpa using size⟩
      |some old=>
        have valid:=kept old (by simp [h])
        obtain ⟨p,pc,pw⟩:=one old valid
        obtain ⟨q,qc,qw⟩:=one new size
        have cmp:=(measured_compare (pay old).run.result (pay new).run.result).2
        have mx:max start.peak (max (pay old).peak (max (2*(pay old).run.result.width+(pay new).peak)
            (measuredCompare (pay old).run.result (pay new).run.result).peak))≤32*U+6*v+32:=by
          apply max_le room;apply max_le (by omega);apply max_le <;> omega
        constructor
        · simp only [next,originalVisit,visitCandidate,h];change WithGates.mk _ _=WithGates.mk _ _
          change WithGates.mk (some (if (measuredCompare (pay old).run.result (pay new).run.result).run.result then new else old)) (start.run.gates+(pay old).run.gates+(pay new).run.gates+_) = _
          rw [show (pay old).run=_ from p,show (pay new).run=_ from q]
        · refine ⟨by simpa only [next,originalVisit,h] using mx,?_⟩
          intro es member
          simp only [next,originalVisit,h,Option.mem_some_iff] at member
          split at member <;> subst es <;> assumption
    obtain ⟨eq,ok⟩:=ih tail next bound.2.2 bound.2.1
    exact ⟨eq.trans (congrArg (jobs.foldl (visitCandidate score)) bound.1),ok⟩

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

noncomputable def measuredTrueWinner (ids:n≤2^v) (rows:List (Record n)) : GateSpace (Option (List (Edge n))) :=
  let precision:=savedPrecision rows
  let wins:=(a.candidateRows ids).reverse.foldl (originalVisit ids rows (val precision.result.word)) ⟨⟨none,0⟩,0⟩
  ⟨⟨wins.run.result,precision.gates+wins.run.gates⟩,max wins.peak (12*(precision.result.width+1))⟩

theorem true_register_run (ids:n≤2^v) (hn:0<n) (rows:List (Record n)) (B:ℕ)
    (fields:∀e∈rows,recordBound B e) :
    let real:=a.measuredTrueWinner ids rows
    real.run=a.trueResult ids rows ∧ real.peak≤32*(1+n*(B+2))+6*v+64:=by
  let p:=savedPrecision rows
  let jobs:=(a.candidateRows ids).reverse
  obtain ⟨_,_,size,width,_⟩:=saved_precision rows B fields
  have narrow:val p.result.word+1≤B+2:=by change val p.result.word≤B+1 at size;omega
  have cap:=Nat.mul_le_mul_left n narrow
  have digit:B+2≤n*(B+2):=Nat.le_mul_of_pos_left _ hn
  have valid (es)(h:es∈jobs):es.length≤n:=a.candidate_length ids es (List.mem_reverse.mp h)
  let w:=val p.result.word
  have ⟨eq,safe⟩:=run_original_visits ids rows w hn jobs valid ⟨⟨none,0⟩,0⟩ (by simp) (Nat.zero_le _)
  constructor
  · simp only [measuredTrueWinner,trueResult];change WithGates.mk _ _=WithGates.mk _ _
    change WithGates.mk (jobs.foldl (originalVisit ids rows w) ⟨⟨none,0⟩,0⟩).run.result (p.gates+(jobs.foldl (originalVisit ids rows w) ⟨⟨none,0⟩,0⟩).run.gates)=_
    rw [eq]
  · change max _ (12*(p.result.width+1))≤_
    apply max_le
    · exact safe.trans (by unfold w;omega)
    · change p.result.width≤B+2 at width;omega

end ReportArrays
end MatchingPTAS.WeightBlocks
