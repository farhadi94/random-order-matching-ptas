import MatchingPTAS.WeightRouterEOFLower
import MatchingPTAS.WeightSerialScoreRegisters
import MatchingPTAS.ResourceSerialCompareSpace

/-! In each score and winner computation, traverse the resident arrays in
the direction that preserves the decoder's ties. Each loop retains only
the current word pair or the index of the current winner. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial
variable {n v w : ℕ}

def visitReport {R : Type} (edge : R→Edge n) (ids : n≤2^v) (e : Edge n)
    (bits : R→WithGates (Word w × Word w)) (old : WithGates (Word w × Word w)) (r : R) :=
  let same := edgeSame ids (edge r) e
  let q := bits r
  let cmp := (measuredCompare (wordRatio old.result) (wordRatio q.result)).run
  let use := gAnd same.result cmp.result
  let a := muxWord use.result q.result.1 old.result.1
  let d := muxWord use.result q.result.2 old.result.2
  WithGates.mk (a.result,d.result) (old.gates+same.gates+q.gates+cmp.gates+use.gates+a.gates+d.gates)

def scanPhysicalReports {R : Type} (edge : R→Edge n) (ids : n≤2^v) (e : Edge n)
    (bits : R→WithGates (Word w × Word w)) (xs : List R) :=
  xs.reverse.foldl (visitReport edge ids e bits) ⟨(zero w,fromNat w 1),0⟩

theorem scan_physical_reports {R : Type} (edge : R→Edge n) (ids : n≤2^v) (e : Edge n)
    (bits : R→WithGates (Word w × Word w)) (xs : List R) :
    scanPhysicalReports edge ids e bits xs = reportLower edge ids e bits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold scanPhysicalReports at *
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, visitReport, (measured_compare ..).1, reportLower]

theorem physical_candidate_score {R : Type} (edge : R→Edge n) (ids : n≤2^v)
    (bits : R→WithGates (Word w × Word w)) (xs : List R) (es : List (Edge n)) :
    scanScore (fun e=>scanPhysicalReports edge ids e bits xs) es zeroRatio 0 =
      scoreReports edge ids bits xs es := by
  simp only [scan_physical_reports]
  exact scan_score_from_zero _ _

def visitCandidate {α : Type} (score : α→WithGates Fraction) (state : WithGates (Option α)) (a : α) : WithGates (Option α) :=
  match state.result with
  | none => ⟨some a,state.gates⟩
  | some old =>
    let p := score old
    let q := score a
    let use := (measuredCompare p.result q.result).run
    ⟨some (if use.result then a else old),state.gates+p.gates+q.gates+use.gates⟩

theorem physical_winner {α : Type} (score : α→WithGates Fraction) (xs : List α) :
    xs.reverse.foldl (visitCandidate score) ⟨none,0⟩=selectBest score xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,selectBest,visitCandidate,(measured_compare ..).1]
    cases (selectBest score xs).result <;> rfl

end MatchingPTAS.WeightBlocks
