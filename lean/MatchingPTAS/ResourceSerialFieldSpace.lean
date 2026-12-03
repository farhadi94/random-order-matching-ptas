import MatchingPTAS.ResourceSerialSlotWrite
import MatchingPTAS.ResourceBankStorage

/-! Bit layouts for every literal field of the serial controller. The
endpoint list encoder preserves its exact order, including noncanonical
orders created by marking arriving rows. -/
namespace MatchingPTAS.Resources.Serial
variable {X Y : Type} {q p n v B cap : ℕ}

structure FieldCode (X : Type) (q : ℕ) where
  put : X→Fin (2^q)
  faithful : Function.Injective put

def FieldCode.pair (x : FieldCode X q) (y : FieldCode Y p) : FieldCode (X×Y) (q+p) :=
  ⟨fun z=>pack₂ (x.put z.1) (y.put z.2),fun _ _ eq=>Prod.ext (x.faithful (pack₂_inj eq).1) (y.faithful (pack₂_inj eq).2)⟩

def FieldCode.pull {U : Type} (code : FieldCode X q) (f : U→X) (inj : Function.Injective f) : FieldCode U q:=
  ⟨fun u=>code.put (f u),code.faithful.comp inj⟩

def FieldCode.fixed (code : FieldCode X q) (k : ℕ) : FieldCode (Fin k→X) (q*k) :=
  ⟨fun f=>packArray (fun j=>code.put (f j)),fun _ _ eq=>funext (fun j=>code.faithful (congrFun (packArray_injective _ _ eq) j))⟩

def oneBit : FieldCode Bool 1 where
  put := fun b=>⟨bit b,by cases b <;> decide⟩
  faithful := by intro a b eq;have same:=congrArg Fin.val eq;cases a <;> cases b <;> simp [bit] at *

def rawWord : (q : ℕ)→FieldCode (Word q) q
  | 0=>⟨fun _=>0,by intro a b;cases a;cases b;intro _;rfl⟩
  | q+1=>
    let repr:=fun z : Word (q+1)=>match z with | .bit b tail=>(tail,b)
    ⟨fun z=>((rawWord q).pair oneBit).put (repr z),by
      intro a b h;have same:=((rawWord q).pair oneBit).faithful h
      cases a;cases b;simp [repr] at same;obtain ⟨rfl,rfl⟩:=same;rfl⟩

def FieldCode.opt (c : FieldCode X q) : FieldCode (Option X) (1+q) :=
  ⟨fun x=>pack₂ (oneBit.put x.isSome) (x.map c.put |>.getD 0),by
    intro a b h;obtain ⟨mode,labels⟩:=pack₂_inj h
    have same:=oneBit.faithful mode
    cases a <;> cases b <;> simp_all [c.faithful.eq_iff]⟩

def FieldCode.list (c : FieldCode X q) (d : ℕ) : FieldCode {xs : List X // xs.length≤d} ((1+q)*d) :=
  (c.opt.fixed d).pull (fun xs i=>xs.val[i.val]?) (by
    intro xs ys h;apply Subtype.ext;apply List.ext_getElem?;intro i
    by_cases small:i<d
    · exact congrFun h ⟨i,small⟩
    · have a:=xs.property
      have b:=ys.property
      have xa : xs.val.length ≤ i :=by omega
      have ya : ys.val.length ≤ i :=by omega
      exact (List.getElem?_eq_none xa).trans (List.getElem?_eq_none ya).symm)


def endpointField (labels : n≤2^v) : FieldCode (Vertices n) ((1+v)*n) :=
  let vertex : FieldCode (Fin n) v:=⟨fun i=>⟨i.val,i.isLt.trans_le labels⟩,fun _ _ e=>Fin.ext (congrArg (fun z : Fin (2^v)=>z.val) e)⟩
  (vertex.list n).pull (fun rows=>⟨rows.rows,rows.length_le⟩) (by intro x y h;cases x;cases y;congr;exact congrArg Subtype.val h)

def recordField (labels : n≤2^v) : FieldCode (SmallRecord n B) (v+v+(B+B)) :=
  ⟨packRecord labels,packRecord_injective labels⟩

def boxField (labels : n≤2^v) : FieldCode {bx : Box (Record n) cap // ∀x∈bx.rows,recordBound B x} (1+(((v+v)+(B+B)+1)*cap)) :=
  ⟨fun x=>packBox labels (x.val.tighten x.property),by
    intro x y h
    have eq:=congrArg (Box.map Subtype.val) (packBox_injective labels h)
    rw [Box.forget_tighten,Box.forget_tighten] at eq
    exact Subtype.ext eq⟩

end MatchingPTAS.Resources.Serial
