import MatchingPTAS.ResourceSerialVoteRate
import MatchingPTAS.ResourceSerialRegister

/-! Persistent register writes use an address comparison and a multiplexer
per row. A signed load is a sign bit and a magnitude word. -/
namespace MatchingPTAS.Resources.Serial
variable {n v w : ℕ}

def writeSigned (ids : n≤2^v) (cells : Vector (Bool×Word w) n) (i : Fin n) (x : Bool×Word w) :=
  let row:=fun j : Fin n=>
    let target:=equal (vertexKey ids i) (vertexKey ids j)
    let sign:=muxBit target.result x.1 cells[j.val].1
    let digits:=muxWord target.result x.2 cells[j.val].2
    WithGates.mk (sign.result,digits.result) (target.gates+sign.gates+digits.gates)
  (Vector.ofFn (fun j=>(row j).result),∑ j,(row j).gates)

theorem write_signed (ids : n≤2^v) (cells : Vector (Bool×Word w) n) (i : Fin n) (x : Bool×Word w) :
    (writeSigned ids cells i x).1=cells.set i.val x ∧ (writeSigned ids cells i x).2≤n*(3*v+4+4*w) := by
  have vertex (j : Fin n) : (equal (vertexKey ids i) (vertexKey ids j)).result=decide (i=j):=by
    apply Bool.eq_iff_iff.mpr
    rw [(equal_spec ..).1,decide_eq_true_eq,show val (vertexKey ids i)=i.val from fromNat_val _ _ (i.isLt.trans_le ids),
      show val (vertexKey ids j)=j.val from fromNat_val _ _ (j.isLt.trans_le ids),Fin.val_inj]
  constructor
  · apply Vector.ext;intro j hj
    let u : Fin n:=⟨j,hj⟩
    have tag:=vertex u
    obtain ⟨s,_⟩:=muxWord_exact (equal (vertexKey ids i) (vertexKey ids u)).result x.2 cells[j].2
    simp only [writeSigned,Vector.getElem_ofFn,Vector.getElem_set]
    change ((muxBit (equal _ (vertexKey ids u)).result x.1 cells[j].1).result,
       (muxWord (equal _ (vertexKey ids u)).result x.2 cells[j].2).result)=_
    rw [s,tag]
    by_cases eq:i=u
    · have ji : i.val=j:=congrArg Fin.val eq
      simp [eq,muxBit,gNot,gAnd,gOr,u]
    · have diff : i.val≠j:=fun h=>eq (Fin.ext h)
      simp [eq,diff,muxBit,gNot,gAnd,gOr]
  · unfold writeSigned
    apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin n=>3*v+4+4*w) ?_).trans_eq (by simp)
    intro j _;dsimp only
    rw [(equal_spec ..).2,(muxWord_exact ..).2];rfl

def activeBoth (ids : n≤2^v) (s : Vertices n) (e : Edge n) : WithGates Bool :=
  let l:=readVertex ids s e.lo
  let h:=readVertex ids s e.hi
  let a:=gAnd l.result h.result
  ⟨a.result,l.gates+h.gates+a.gates⟩

theorem active_both (ids : n≤2^v) (s : Vertices n) (e : Edge n) :
    (activeBoth ids s e).result=decide (e.lo∈s.rows.toFinset ∧ e.hi∈s.rows.toFinset) ∧
    (activeBoth ids s e).gates≤2*(n*(3*v))+1 := by
  obtain ⟨lo,lc⟩:=read_vertex ids s e.lo
  obtain ⟨hi,hc⟩:=read_vertex ids s e.hi
  exact ⟨Bool.eq_iff_iff.mpr (by simp [activeBoth,gAnd,lo,hi]),by change _+_+1≤_;omega⟩

def updateCells (ids : n≤2^v) (s : Vertices n) (l f : Vector (Bool×Word w) n) (e : Edge n) :=
  let active:=activeBoth ids s e
  if active.result then
    let nil:=(false,zero w)
    let l₁:=readVectorCell ids l e.lo nil
    let l₂:=readVectorCell ids l e.hi nil
    let f₁:=readVectorCell ids f e.lo nil
    let f₂:=readVectorCell ids f e.hi nil
    let x:=signedAdd l₁.result f₂.result
    let y:=signedAdd l₂.result f₁.result
    let first:=writeSigned ids l e.lo x.result
    let second:=writeSigned ids first.1 e.hi y.result
    WithGates.mk second.1 (active.gates+l₁.gates+l₂.gates+f₁.gates+f₂.gates+x.gates+y.gates+first.2+second.2)
  else ⟨l,active.gates⟩

theorem update_cells (ids : n≤2^v) (s : Vertices n) (l f : Vector (Bool×Word w) n) (e : Edge n)
    (D : ℕ) (lo : val l[e.lo.val].2+val f[e.hi.val].2<2^w) (hi : val l[e.hi.val].2+val f[e.lo.val].2<2^w) :
    (updateCells ids s l f e).result.map (loadValue D)=updateQ s.rows.toFinset
      (fun i=>loadValue D f[i.val]) (l.map (loadValue D)) e ∧
    (updateCells ids s l f e).gates≤6*(n*(3*v))+1+2*(12*w+1)+2*(n*(3*v+4+4*w)) := by
  obtain ⟨active,ac⟩:=active_both ids s e
  obtain ⟨written,bound⟩:=add_endpoints D s.rows.toFinset l f e lo hi
  by_cases yes:e.lo∈s.rows.toFinset ∧ e.hi∈s.rows.toFinset
  · have flag : (activeBoth ids s e).result=true:=active.trans (by simp [yes])
    have valx:=(signed_add _ _ lo).2
    have valy:=(signed_add _ _ hi).2
    let nil:=(false,zero w)
    obtain ⟨a,ca⟩:=read_vector_cell ids l e.lo nil
    obtain ⟨b,cb⟩:=read_vector_cell ids l e.hi nil
    obtain ⟨c,cc⟩:=read_vector_cell ids f e.lo nil
    obtain ⟨d,cd⟩:=read_vector_cell ids f e.hi nil
    have first:=write_signed ids l e.lo (signedAdd l[e.lo.val] f[e.hi.val]).result
    have second:=write_signed ids (l.set e.lo.val (signedAdd l[e.lo.val] f[e.hi.val]).result)
      e.hi (signedAdd l[e.hi.val] f[e.lo.val]).result
    dsimp only [nil] at a b c d ca cb cc cd
    simp only [updateCells,flag,if_true,a,b,c,d,first.1,second.1]
    exact ⟨by simpa [addEndpoints,yes] using written,by omega⟩
  · have flag : (activeBoth ids s e).result=false:=active.trans (decide_eq_false yes)
    simp only [updateCells,flag,Bool.false_eq_true,if_false,updateQ,if_neg yes,true_and]
    omega

end MatchingPTAS.Resources.Serial
