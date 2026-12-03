import MatchingPTAS.WeightSeenRows
import MatchingPTAS.WeightStreamingProgram
import MatchingPTAS.WeightOriginalPackedWinner
import MatchingPTAS.WeightResidentFieldTap
import MatchingPTAS.ResourceSerialCommonGrid

/-! Replace the logical field reader in the winner circuit by the two
bit slices of the packed saved row. The complete gate-and-peak result is
unchanged on every reached input state, for every candidate list. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength
set_option allowUnsafeReducibility true in
attribute [local reducible] SmallRecord recordBound
variable {n v H : ℕ}

/-- Rewiring the low bits agrees with the numerical word specification,
even when the requested width discards significant high bits. -/
theorem resize_to_value (w:ℕ) (x:Word H) : resizeWord w x=fromNat w (val x):=by
  induction w generalizing H with
  | zero=>rfl
  | succ w ih=>
    cases x with
    | nil=>change Word.bit false (resizeWord w .nil)=Word.bit false (fromNat w 0)
           exact congrArg (Word.bit false) (ih (Word.nil))
    | bit b xs=>
      have high : (bit b+2*val xs)/2=val xs:=by cases b <;> simp [bit] <;> omega
      have low : decide ((bit b+2*val xs)%2=1)=b:=by cases b <;> simp [bit] <;> omega
      change Word.bit b (resizeWord w xs)=Word.bit (decide ((bit b+2*val xs)%2=1)) (fromNat w ((bit b+2*val xs)/2))
      rw [low,high,ih]

/-- The original fraction fetched for each summand uses these two existing
register slices. Padding or truncating either operand is wiring. -/
def wireOriginalWords (ids:n≤2^v) (w:ℕ) (r:SmallRecord n H) : WithGates (Word w×Word w):=
  let fields:=savedFields (v:=v) (B:=H) (fromNat _ (packRecord ids r).val)
  ⟨(resizeWord w fields.num,resizeWord w fields.den),0⟩

theorem wire_original_words (ids:n≤2^v) (w:ℕ) (r:SmallRecord n H):
    wireOriginalWords ids w r=originalWords w r.val:=by
  let d:=savedFields (v:=v) (B:=H) (fromNat _ (packRecord ids r).val)
  have source:d=storedDigits H r.val:=packed_fields ids r
  have correct:d.Correct r.val:=source.symm ▸ stored_digits H r.val r.property
  have num:resizeWord w d.num=fromNat w r.val.weight.num.natAbs:=
    (resize_to_value w _).trans (congrArg (fromNat w) correct.1)
  have den:resizeWord w d.den=fromNat w r.val.weight.den:=
    (resize_to_value w _).trans (congrArg (fromNat w) correct.2)
  exact congrArg (fun x=>(⟨x,0⟩:WithGates (Word w×Word w))) (Prod.ext num den)

def wireProbe (ids:n≤2^v) : List (SmallRecord n H) → GateSpace PowerRow
  | [] => ⟨⟨⟨1,fromNat 1 1⟩,0⟩,1⟩
  | a::rows =>
    let digits:=savedFields (v:=v) (B:=H) (fromNat _ (packRecord ids a).val)
    probePrecision (fun _=>digits) (wireProbe ids rows) a.val

theorem wire_probe (ids:n≤2^v) (rows:List (SmallRecord n H)) :
    wireProbe ids rows=probeFields (storedDigits H) (rows.map Subtype.val) := by
  induction rows with
  | nil=>rfl
  | cons a rows ih=>
    simp only [wireProbe,packed_fields,ih,List.map_cons,probeFields,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] <;> rfl

def wireOriginalScore (ids:n≤2^v) (rows:List (SmallRecord n H)) (candidates:List (List (Edge n))) :
    GateSpace (Option (List (Edge n))) :=
  let header:=wireProbe ids rows
  let next:=originalVisit ids (rows.map Subtype.val) (val header.run.result.word)
  let winner:=candidates.reverse.foldl next ⟨⟨none,0⟩,0⟩
  ⟨⟨winner.run.result,header.run.gates+winner.run.gates⟩,max header.peak winner.peak⟩

theorem wire_original_score (ids:n≤2^v) (rows:List (SmallRecord n H)) (candidates:List (List (Edge n))) :
    wireOriginalScore ids rows candidates=packedOriginalScore ids (storedDigits H) (rows.map Subtype.val) candidates:=by
  let finish:=fun pr : GateSpace PowerRow=>
    let win:=candidates.reverse.foldl (originalVisit ids (rows.map Subtype.val) (val pr.run.result.word)) ⟨⟨none,0⟩,0⟩
    (⟨⟨win.run.result,pr.run.gates+win.run.gates⟩,max pr.peak win.peak⟩:GateSpace (Option (List (Edge n))))
  exact congrArg finish (wire_probe ids rows)

theorem StreamingProgram.reached_packed_scores (p:StreamingProgram n) (xs:List (InputFraction n)) :
    let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
    ∀z∈bank.2.support,∃rows:List (SmallRecord n bank.1),rows.map Subtype.val=z.value.2 ∧
      ∀candidates,wireOriginalScore p.ids rows candidates=
        packedOriginalScore p.ids (storedDigits bank.1) z.value.2 candidates := by
  intro bank z hz
  have fit:∀y∈z.value.2,recordBound bank.1 y:=seen_rows_fit p.base p.resident p.scan p.ids p.storage p.childReader xs z hz
  let rows:List (SmallRecord n bank.1):=z.value.2.attach.map (fun y=>⟨y.val,fit y.val y.property⟩)
  have same:rows.map Subtype.val=z.value.2:=by
    simp [rows,List.map_map,Function.comp_def]
  exact ⟨rows,same,fun candidates=>(wire_original_score p.ids rows candidates).trans (congrArg
    (fun rs=>packedOriginalScore p.ids (storedDigits bank.1) rs candidates) same)⟩

end MatchingPTAS.WeightBlocks
