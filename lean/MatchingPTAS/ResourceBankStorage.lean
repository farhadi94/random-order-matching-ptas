import MatchingPTAS.ResourceBank
import MatchingPTAS.ResourceCopies

/-! # Physical capped buffers fit the parallel architecture's bit budget -/
namespace MatchingPTAS.Resources

def recordBound (B : ℕ) {n : ℕ} (x : Record n) := Fits B x.weight.num.natAbs ∧ Fits B x.weight.den

def Box.map {A C : Type*} {cap : ℕ} (f : A→C) : Box A cap→Box C cap
  | .stopped => .stopped
  | .live r h => .live (r.map f) (by simpa using h)

def Box.tighten {n cap B : ℕ} (b : Box (Record n) cap) (h : ∀x∈b.rows,recordBound B x) : Box (SmallRecord n B) cap := by
  cases b with
  | stopped => exact .stopped
  | live r fit =>
    change ∀ x∈r,recordBound B x at h
    exact .live (r.attachWith _ h) ((List.length_attachWith (H:=h)).le.trans fit)

theorem Box.forget_tighten {n cap B : ℕ} (b : Box (Record n) cap) (h : ∀x∈b.rows,recordBound B x) :
    (b.tighten h).map Subtype.val=b := by
  cases b with
  | stopped => rfl
  | live r fit =>
    change Box.live (((r.attachWith (recordBound B) h).map Subtype.val)) _ = Box.live r fit
    congr 1
    exact List.attachWith_map_subtype_val h

def Box.mode {A : Type*} {cap : ℕ} : Box A cap → Fin (2^1)
  | .stopped => 0
  | .live _ _ => 1

def packBox {n cap B v : ℕ} (labels : n≤2^v) (b : Box (SmallRecord n B) cap) :
    Fin (2^(1+(((v+v)+(B+B)+1)*cap))) :=
  pack₂ b.mode (packArray (fun i : Fin cap => packSlot labels b.rows[i.val]?))

theorem packBox_injective {n cap B v : ℕ} (labels : n≤2^v) :
    Function.Injective (packBox (cap:=cap) (B:=B) labels) := by
  intro b c h
  obtain ⟨mode,rr⟩ := pack₂_inj h
  have rows : b.rows=c.rows := by
    apply List.ext_getElem?;intro i
    by_cases active : i<cap
    · exact packSlot_injective labels (congrFun (packArray_injective _ _ rr) ⟨i,active⟩)
    · have a := b.rows_le;have a' := c.rows_le
      simp [List.getElem?_eq_none (by omega : b.rows.length ≤ i),List.getElem?_eq_none (by omega : c.rows.length ≤ i)]
  cases b <;> cases c
  · rfl
  · simp [Box.mode] at mode
  · simp [Box.mode] at mode
  · cases rows;rfl

def boundedBank (n k cap B : ℕ) := {b : Bank n k cap // ∀j,∀x∈(b j).rows,recordBound B x}

def encodeBank {n k cap B v : ℕ} (labels : n≤2^v) (b : boundedBank n k cap B) :
    Fin (2^((1+(((v+v)+(B+B)+1)*cap))*k)) :=
  packArray (fun j => packBox labels ((b.1 j).tighten (b.2 j)))

theorem encodeBank_injective {n k cap B v : ℕ} (labels : n≤2^v) :
    Function.Injective (encodeBank (k:=k) (cap:=cap) (B:=B) labels) := by
  intro b c eq
  apply Subtype.ext;funext j
  have box := packBox_injective labels (congrFun (packArray_injective _ _ eq) j)
  have orig := congrArg (Box.map (fun x : SmallRecord n B => x.val)) box
  change ((b.val j).tighten (b.2 j)).map Subtype.val = ((c.val j).tighten (c.2 j)).map Subtype.val at orig
  simpa only [Box.forget_tighten] using orig

/-- B enters only this analysis of the realized state. The one-pass transitions
and cap enforcement themselves need no advance bound on the input precision. -/
theorem actual_bank_fits {n k cap B : ℕ} (select : Bank n k cap→Fin k→Record n→Bool)
    (xs : List (Record n)) (inputs : ∀x∈xs,recordBound B x) :
    ∃ b : boundedBank n k cap B,b.val=xs.foldl (bankWrite select) (emptyBank n k cap) := by
  refine ⟨⟨_,?_⟩,rfl⟩
  intro j x hx
  apply inputs x
  simpa [emptyBank,Box.rows] using bank_sources select xs (emptyBank n k cap) j x hx

end MatchingPTAS.Resources
