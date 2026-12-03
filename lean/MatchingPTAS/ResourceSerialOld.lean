import MatchingPTAS.ResourceSerialFilters
import MatchingPTAS.ResourceSerialTags
import MatchingPTAS.ResourcePriceCallback

/-! # Label provenance, colors and cutoffs in the local test
One scan of the physical training rows selects earlier reference edges using
the actual bounded slot tags, the synthetic support and the censor. -/
namespace MatchingPTAS.Resources.Serial
open PriceRound

def acceptOld {n k cap a b} (ids : n≤2^a) (W : ℕ) (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k)
    (boxes : Vector (Box (Record n) cap) k) (fresh : Finset (Edge n)) (x : Record n) : WithGates Bool :=
  let tags:=archiveTags ids W boxes x
  let miss:=checkAll (fun j : Fin k=>
    let a:=gAnd (decide (j.val<r.oldStart)) tags.1[j.val]
    let no:=gNot a.result
    ⟨no.result,a.gates+no.gates⟩) (List.finRange k) 0
  let yes:=gNot miss.result
  let keep:=checkEdge ids x.edge (edgeArray fresh)
  let mask:=vertexRows cs[r.oldCensor.val]
  let l:=readVertex ids mask x.edge.lo
  let h:=readVertex ids mask x.edge.hi
  let some:=gOr l.result h.result
  let clear:=gNot some.result
  let both:=gAnd keep.result yes.result
  let last:=gAnd clear.result both.result
  ⟨last.result,tags.2+miss.gates+yes.gates+keep.gates+l.gates+h.gates+some.gates+clear.gates+both.gates+last.gates⟩

def oldCost (n k cap a W D : ℕ) := k*(cap*(6*a+6*W+4)+1)+2*k+D*(6*a)+2*(n*(3*a))+5

theorem accept_old {n k cap a b W} (ids : n≤2^a) (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k)
    (boxes : Vector (Box (Record n) cap) k) (fresh : Finset (Edge n)) (x : Record n)
    (sx : recordBound W x) (valid : ∀j : Fin k,∀y∈boxes[j.val].rows,recordBound W y) :
    let early:=(List.finRange k).any (fun j=>decide (j.val<r.oldStart) && (knownTags boxes x)[j.val])
    (acceptOld ids W r cs boxes fresh x).result=decide (x.edge∈fresh ∧ early=true ∧ x.edge.lo∉cs[r.oldCensor.val] ∧ x.edge.hi∉cs[r.oldCensor.val]) ∧
    (acceptOld ids W r cs boxes fresh x).gates≤oldCost n k cap a W fresh.card := by
  intro early
  let tag:=archiveTags ids W boxes x
  let f:=fun j : Fin k=>
    let a:=gAnd (decide (j.val<r.oldStart)) tag.1[j.val]
    let no:=gNot a.result
    WithGates.mk no.result (a.gates+no.gates)
  let miss:=checkAll f (List.finRange k) 0
  let mask:=vertexRows cs[r.oldCensor.val]
  obtain ⟨eq,tc⟩:=archive_tags ids boxes x sx valid
  obtain ⟨me,mc⟩:=check_all f (List.finRange k) 0 2 (fun _ _=>le_rfl)
  obtain ⟨ke,kc⟩:=check_edge ids x.edge (edgeArray fresh)
  obtain ⟨leq,lc⟩:=read_vertex ids mask x.edge.lo
  obtain ⟨heq,hc⟩:=read_vertex ids mask x.edge.hi
  have mr : miss.result=(!early):=by
    change (checkAll f _ 0).result=_
    rw [me]
    simp [f,tag,eq,gNot,gAnd,early,List.all_eq_not_any_not]
  have maskEq : mask.rows.toFinset=cs[r.oldCensor.val]:=by simp [mask,vertexRows]
  have L : (readVertex ids mask x.edge.lo).result=decide (x.edge.lo∈cs[r.oldCensor.val]):=by
    apply Bool.eq_iff_iff.mpr;rw [leq];simp [mask,vertexRows]
  have R : (readVertex ids mask x.edge.hi).result=decide (x.edge.hi∈cs[r.oldCensor.val]):=by
    apply Bool.eq_iff_iff.mpr;rw [heq];simp [mask,vertexRows]
  constructor
  · change (!( (readVertex ids mask x.edge.lo).result || (readVertex ids mask x.edge.hi).result) &&
        ((checkEdge ids x.edge (edgeArray fresh)).result && !miss.result))=_
    rw [L,R,ke,mr];apply Bool.eq_iff_iff.mpr;simp; tauto
  · change tag.2+miss.gates+1+(checkEdge ids x.edge (edgeArray fresh)).gates+
        (readVertex ids mask x.edge.lo).gates+(readVertex ids mask x.edge.hi).gates+1+1+1+1≤_
    change tag.2≤_ at tc;change miss.gates≤_ at mc
    simp only [Nat.zero_add,List.length_finRange] at mc
    rw [length_edgeArray] at kc
    unfold oldCost;omega

def selectOld {n k cap a b} (ids : n≤2^a) (W : ℕ) (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k)
    (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n)) (fresh : Finset (Edge n)) :=
  let job:=markedRows (acceptOld ids W r cs boxes fresh) rows [] 0
  ((job.result.map Record.edge).toFinset,job.gates)

theorem select_old {n k cap a b W} (ids : n≤2^a) (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k)
    (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n)) (fresh : Finset (Edge n))
    (sx : ∀x∈rows,recordBound W x) (valid : ∀j : Fin k,∀y∈boxes[j.val].rows,recordBound W y) :
    (selectOld ids W r cs boxes rows fresh).1=physicalOld r cs boxes rows fresh ∧
    (selectOld ids W r cs boxes rows fresh).2≤rows.length*oldCost n k cap a W fresh.card := by
  obtain ⟨v,c⟩:=marked_rows (acceptOld ids W r cs boxes fresh) rows [] 0 _
    (fun x hx=>(accept_old ids r cs boxes fresh x (sx _ hx) valid).2)
  constructor
  · ext e;simp only [selectOld,v,List.reverse_nil,List.nil_append,physicalOld,cutoffRecords,earlier,clear,
      List.mem_toFinset,List.mem_map,List.mem_filter,Finset.mem_filter,Finset.mem_image,decide_eq_true_eq]
    constructor
    · rintro ⟨x,⟨hx,y⟩,rfl⟩;rw [(accept_old ids r cs boxes fresh x (sx _ hx) valid).1] at y
      simp only [decide_eq_true_eq] at y
      exact ⟨⟨x,⟨⟨hx,y.1⟩,y.2.1⟩,rfl⟩,y.2.2⟩
    · rintro ⟨⟨x,⟨⟨hx,hf⟩,hy⟩,rfl⟩,hl,hr⟩
      refine ⟨x,⟨hx,?_⟩,rfl⟩
      rw [(accept_old ids r cs boxes fresh x (sx _ hx) valid).1]
      exact decide_eq_true ⟨hf,hy,hl,hr⟩
  · simpa only [selectOld,Nat.zero_add] using c

end MatchingPTAS.Resources.Serial
