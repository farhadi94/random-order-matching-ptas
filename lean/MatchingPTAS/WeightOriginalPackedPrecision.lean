import MatchingPTAS.WeightOriginalHeader

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n : ℕ}

structure OriginalDigits where
  width : ℕ
  num : Word width
  den : Word width

def OriginalDigits.Correct (t:OriginalDigits) (r:Record n) :=
  val t.num=r.weight.num.natAbs ∧ val t.den=r.weight.den

/-- This is the value description of a physical original record's two
fixed-width fields. The separate wire tap recovers them from packRecord. -/
def storedDigits (B:ℕ) (r:Record n) : OriginalDigits :=
  ⟨B,fromNat B r.weight.num.natAbs,fromNat B r.weight.den⟩

theorem stored_digits (B:ℕ) (r:Record n) (fits:recordBound B r) : (storedDigits B r).Correct r:=
  ⟨fromNat_val _ _ fits.1,fromNat_val _ _ fits.2⟩

def probePrecision (t:Record n→OriginalDigits) (z:GateSpace PowerRow) (r:Record n) : GateSpace PowerRow :=
  let a:=t r
  let header:=readHeader a.num a.den 0 (fieldLiteral 1)
  let top:=takeMax z.run.result header.run.result
  ⟨⟨top.result,z.run.gates+top.gates+header.run.gates⟩,
    max z.peak (max (z.run.result.width+2*a.width+header.peak)
        (z.run.result.width+header.run.result.width+top.gates+2))⟩

def probeFields (t:Record n→OriginalDigits) (rows:List (Record n)) : GateSpace PowerRow :=
  rows.reverse.foldl (probePrecision t) ⟨⟨⟨1,fromNat 1 1⟩,0⟩,1⟩

theorem probe_fields (t:Record n→OriginalDigits) (rows:List (Record n)) (B:ℕ)
    (room:∀r∈rows,(t r).width≤B) (fields:∀r∈rows,(t r).Correct r) :
    let z:=probeFields t rows;let p:=savedPrecision rows
    z.run.result=p.result ∧ z.run.gates≤p.gates+rows.length*(B*(2*(B+2)+3)) ∧
    z.peak≤14*(B+2)+8:=by
  have fit (r)(h:r∈rows):recordBound B r:=by
    let b:=t r
    have bound:=Nat.pow_le_pow_right (by decide:0<2) (room r h)
    exact ⟨(fields r h).1 ▸ (val_lt b.num).trans_le bound,(fields r h).2 ▸ (val_lt b.den).trans_le bound⟩
  induction rows with
  | nil=>exact ⟨rfl,Nat.zero_le _,by simp [probeFields]⟩
  | cons r rows ih=>
    let source:=t r
    let z:=probeFields t rows
    let b:=readHeader source.num source.den 0 (fieldLiteral 1)
    have cap:source.width≤B:=room r List.mem_cons_self
    have cost:source.width*(2*(source.width+2)+3)≤B*(2*(B+2)+3):=by gcongr
    obtain ⟨be,bw,bp⟩:=original_header r source.num source.den (fields r List.mem_cons_self).1 (fields r List.mem_cons_self).2
    change b.run.result=widthField r at be
    have headW:(widthField r).width≤B+2:=by
      change Nat.log 2 (rowBits r)+1≤_
      have h:=row_bits_le B r (fit r List.mem_cons_self);have l:=Nat.log_le_self 2 (rowBits r);omega
    have rowsFit:=fun x (hx:x∈rows)=>fit x (List.mem_cons_of_mem _ hx)
    obtain ⟨eq,cached,safe⟩:=ih (fun x hx=>room x (List.mem_cons_of_mem _ hx)) (fun x hx=>fields x (List.mem_cons_of_mem _ hx)) rowsFit
    change z.run.result=(savedPrecision rows).result at eq
    obtain ⟨_,_,_,acc,_⟩:=saved_precision rows B rowsFit
    let top:=takeMax z.run.result b.run.result
    have lim:top.gates≤10*(B+2):=by
      rw [show top.gates=_ from (take_max z.run.result b.run.result).2.2,eq,be]
      exact Nat.mul_le_mul_left _ (max_le acc headW)
    have next:probeFields t (r::rows)=probePrecision t z r:=by
      simp [probeFields,List.reverse_cons,List.foldl_append,z]
    change _ ∧ _ ∧ _
    rw [next]
    constructor
    · change (takeMax z.run.result b.run.result).result=_
      rw [eq,be] <;> rfl
    · constructor
      · change z.run.gates+top.gates+b.run.gates≤_
        change b.run.gates≤_ at bw;change z.run.gates≤_ at cached
        change _≤(savedPrecision rows).gates+(takeMax _ _).gates+(_+1)*_
        have tg:top.gates=(takeMax (savedPrecision rows).result (widthField r)).gates:=by unfold top;rw [eq,be]
        rw [tg,Nat.succ_mul];omega
      · change max z.peak (max (z.run.result.width+2*source.width+b.peak)
            (z.run.result.width+b.run.result.width+top.gates+2))≤_
        change b.peak≤_ at bp
        rw [eq,be]
        exact max_le safe (max_le (by omega) (by omega))
end MatchingPTAS.WeightBlocks
