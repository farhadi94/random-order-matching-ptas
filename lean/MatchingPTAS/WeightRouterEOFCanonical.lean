import MatchingPTAS.WeightRouterEOFProbeCircuit
import MatchingPTAS.WeightRouterEOFLabelCost
import Mathlib.Data.List.Sort

/-! Build an ID-ordered, duplicate-free edge array from retained row positions.
Subsequent ordered edge arrays are filtered views of this one array. -/
namespace MatchingPTAS.Resources.Serial
open Finset Improvement WeightBlocks ProbeWires UnknownLength
variable {n v:ℕ}

def edgeId (e:Edge n) := finProdFinEquiv (e.lo,e.hi)
def byEndpoint (a b:Edge n) := edgeId a≤edgeId b
instance : DecidableRel (byEndpoint (n:=n)):=fun a b=>inferInstanceAs (Decidable (edgeId a≤edgeId b))
instance : Std.Total (byEndpoint (n:=n)):=⟨fun a b=>le_total (edgeId a) (edgeId b)⟩
instance : IsTrans (Edge n) byEndpoint:=⟨fun _ _ _=>le_trans⟩
private theorem id_inj : Function.Injective (edgeId (n:=n)):=by
  intro x y h
  have eq:=finProdFinEquiv.injective h
  exact Edge.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)
instance : Std.Antisymm (byEndpoint (n:=n)):=⟨fun _ _ a b=>id_inj (le_antisymm a b)⟩

private theorem order_digit (radix h1 l1 h2 l2:ℕ) (a:l1<radix) (b:l2<radix) :
    l1+radix*h1≤l2+radix*h2 ↔ h1<h2 ∨ (h1=h2 ∧ l1≤l2) := by
  rcases lt_trichotomy h1 h2 with less|eq|greater
  · have z:=Nat.mul_le_mul_left radix less
    rw [Nat.mul_succ] at z
    omega
  · subst h2;simp
  · have z:=Nat.mul_le_mul_left radix greater
    rw [Nat.mul_succ] at z
    omega

def compareEdge (ids:n≤2^v) (x y:Edge n) :=
  let c:=below (edgeKey ids y) (edgeKey ids x)
  let d:=gNot c.result
  (⟨d.result,c.gates+d.gates⟩:WithGates Bool)

theorem compare_edge (ids:n≤2^v) (x y:Edge n) :
   (compareEdge ids x y).result=decide (byEndpoint x y) ∧ (compareEdge ids x y).gates=12*v+2 := by
  have key (e:Edge n):val (edgeKey ids e)=e.hi.val+2^v*e.lo.val:=fromNat_val _ _ (edgeCode ids e).isLt
  have eq:val (edgeKey ids x)≤val (edgeKey ids y) ↔ byEndpoint x y:=by
    rw [key,key,order_digit _ _ _ _ _ (x.hi.isLt.trans_le ids) (y.hi.isLt.trans_le ids)]
    exact (order_digit _ _ _ _ _ x.hi.isLt y.hi.isLt).symm
  obtain ⟨a,b⟩:=below_spec (edgeKey ids y) (edgeKey ids x)
  constructor
  · simp only [compareEdge,gNot,a];apply Bool.eq_iff_iff.mpr;simpa using eq
  · change (below _ _).gates+1=_;rw [b];omega

def insertReportEdge (ids:n≤2^v) (e:Edge n) : List (Edge n)→WithGates (List (Edge n))
  | [] => ⟨[e],0⟩
  | x::xs =>
    let h:=compareEdge ids e x
    if h.result then ⟨e::x::xs,h.gates+1⟩ else
      let rest:=insertReportEdge ids e xs
      ⟨x::rest.result,h.gates+1+rest.gates⟩

theorem insert_report_edge (ids:n≤2^v) (e:Edge n) (xs:List (Edge n)) :
    (insertReportEdge ids e xs).result=xs.orderedInsert byEndpoint e ∧
    (insertReportEdge ids e xs).gates≤xs.length*(12*v+3) := by
  induction xs with
  | nil=>exact ⟨rfl,Nat.zero_le _⟩
  | cons x xs ih=>
    obtain ⟨cmp,c⟩:=compare_edge ids e x
    by_cases h:byEndpoint e x
    · simp only [insertReportEdge,cmp,decide_eq_true h,if_true,List.orderedInsert_cons_of_le byEndpoint xs h,true_and,c,List.length_cons,Nat.succ_mul (n:=xs.length) (m:=12*v+3)];omega
    · simp only [insertReportEdge,cmp,decide_eq_false h,Bool.false_eq_true,if_false,List.orderedInsert_of_not_le byEndpoint xs h,ih.1,true_and,c,List.length_cons,Nat.succ_mul (n:=xs.length) (m:=12*v+3)];omega

def sortEdges (ids:n≤2^v) : List (Edge n)→WithGates (List (Edge n))
  | [] => ⟨[],0⟩
  | x::xs =>
    let tail:=sortEdges ids xs
    let add:=insertReportEdge ids x tail.result
    ⟨add.result,tail.gates+add.gates⟩

theorem sort_edges (ids:n≤2^v) (xs:List (Edge n)) :
    (sortEdges ids xs).result=xs.insertionSort byEndpoint ∧ (sortEdges ids xs).gates≤xs.length^2*(12*v+3) := by
  induction xs with
  |nil=>exact ⟨rfl,Nat.zero_le _⟩
  |cons e xs ih=>
   let tail:=sortEdges ids xs
   have ze:=insert_report_edge ids e tail.result
   have same:tail.result.Perm xs:=ih.1 ▸ List.perm_insertionSort _ xs
   refine ⟨ze.1.trans (congrArg (List.orderedInsert byEndpoint e) ih.1),?_⟩
   change tail.gates+(insertReportEdge ids e tail.result).gates≤_
   rw [same.length_eq] at ze
   apply (Nat.add_le_add ih.2 ze.2).trans
   rw [←Nat.add_mul,List.length_cons];gcongr;nlinarith

theorem ordered_table (ids:n≤2^v) (xs:List (Edge n)) (unique:xs.Nodup) :
    (sortEdges ids xs).result=edgeArray xs.toFinset := by
  obtain ⟨eq,_⟩:=sort_edges ids xs
  have perm:=List.perm_insertionSort byEndpoint xs
  have nod:=perm.nodup_iff.mpr unique
  have ans: xs.toFinset.sort byEndpoint=xs.insertionSort byEndpoint:=by
    have same : (xs.insertionSort byEndpoint).toFinset=xs.toFinset:=by ext f;simpa only [List.mem_toFinset] using perm.mem_iff
    rw [←same]
    exact (List.toFinset_sort byEndpoint nod).mpr (List.pairwise_insertionSort _ _)
  exact eq.trans ans.symm

theorem ordered_view (B:Finset (Edge n)) (p:Edge n→Prop) [DecidablePred p] :
    (edgeArray B).filter (fun e=>decide (p e))=edgeArray (B.filter p) := by
  let xs:=edgeArray B
  let ys:=xs.filter (fun e=>decide (p e))
  have nod:xs.Nodup:=Finset.sort_nodup B byEndpoint
  have sorted:xs.Pairwise byEndpoint:=Finset.pairwise_sort B byEndpoint
  have cover:ys.toFinset=B.filter p:=by ext e;simp [ys,xs]
  change ys=(B.filter p).sort byEndpoint
  rw [←cover]
  exact ((List.toFinset_sort byEndpoint (nod.filter _)).mpr (sorted.filter _)).symm

def canonicalRows (ids:n≤2^v) (B:ℕ) (xs:List (Record n)) :=
  let once:=distinctRows ids B xs
  let sorted:=sortEdges ids (once.result.map Record.edge)
  (⟨sorted.result,once.gates+sorted.gates⟩:WithGates (List (Edge n)))

theorem canonical_rows (ids:n≤2^v) (B:ℕ) (G:GraphInput n) (xs:List (Record n))
    (seen:∀x∈xs,x∈G.records) (fit:∀x∈xs,recordBound B x) :
    (canonicalRows ids B xs).result=edgeArray (edgeSet xs.toFinset) ∧
    (canonicalRows ids B xs).gates≤xs.length^2*(18*v+6*B+9) := by
  have once:=distinct_rows ids B xs fit
  let ys:=(distinctRows ids B xs).result
  have inj (a b:Record n) (ha:a∈ys) (hb:b∈ys) (eq:a.edge=b.edge) : a=b:=by
    have sa:a∈xs:=List.mem_dedup.mp (once.1 ▸ ha)
    have sb:b∈xs:=List.mem_dedup.mp (once.1 ▸ hb)
    have wa:=((G.mem_records a).mp (seen a sa)).2
    have wb:=((G.mem_records b).mp (seen b sb)).2
    have same:=wa.trans ((congrArg G.w eq).trans wb.symm)
    cases a;cases b;dsimp at eq same;cases eq;cases same;rfl
  have unique:ys.Nodup:=by rw [show ys=xs.dedup from once.1];exact List.nodup_dedup _
  have clean:(ys.map Record.edge).Nodup:=by
    rw [List.nodup_map_iff_inj_on unique]
    intro a ha b hb eq
    exact inj a b ha hb eq
  have cover:(ys.map Record.edge).toFinset=edgeSet xs.toFinset:=by ext e;simp [ys,once.1,edgeSet]
  have size:ys.length≤xs.length:=by rw [show ys=xs.dedup from once.1];exact (List.dedup_sublist _).length_le
  have sorted:=ordered_table ids (ys.map Record.edge) clean
  have cost:=(sort_edges ids (ys.map Record.edge)).2
  rw [List.length_map] at cost
  refine ⟨sorted.trans (congrArg edgeArray cover),?_⟩
  apply (Nat.add_le_add once.2 (cost.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2)))).trans
  exact le_of_eq (by ring)

end MatchingPTAS.Resources.Serial
