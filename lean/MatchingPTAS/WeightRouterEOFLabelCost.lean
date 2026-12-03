import MatchingPTAS.WeightRouterEOFRows
import MatchingPTAS.WeightSerialLower

/-! Returning the selected integer labels from physical archive rows.
Duplicate rows in different slots are removed by comparing the actual
endpoints and the reduced positive rational fields. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n v : ℕ}

def rowSame (ids:n≤2^v) (B:ℕ) (x y:Record n) :=
  let e:=edgeSame ids x.edge y.edge
  let p:=equal (fromNat B x.weight.num.natAbs) (fromNat B y.weight.num.natAbs)
  let q:=equal (fromNat B x.weight.den) (fromNat B y.weight.den)
  let w:=gAnd p.result q.result
  let both:=gAnd e.result w.result
  (⟨both.result,e.gates+p.gates+q.gates+w.gates+both.gates⟩ : WithGates Bool)

theorem row_same (ids:n≤2^v) (B:ℕ) (x y:Record n) (fitX:recordBound B x) (fitY:recordBound B y) :
    (rowSame ids B x y).result=decide (x=y) ∧ (rowSame ids B x y).gates=6*v+6*B+3:=by
  have p:=equal_spec (fromNat B x.weight.num.natAbs) (fromNat B y.weight.num.natAbs)
  have q:=equal_spec (fromNat B x.weight.den) (fromNat B y.weight.den)
  rw [fromNat_val _ _ fitX.1,fromNat_val _ _ fitY.1] at p
  rw [fromNat_val _ _ fitX.2,fromNat_val _ _ fitY.2] at q
  have e:=edge_same ids x.edge y.edge
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [rowSame,gAnd,Bool.and_eq_true,decide_eq_true_eq,e.1,p.1,q.1]
    constructor
    · rintro ⟨edge,numer,den⟩
      have pos:=Rat.num_pos.mpr x.positive
      have pos':=Rat.num_pos.mpr y.positive
      have eq:=Rat.ext (show x.weight.num=y.weight.num by omega) den
      cases x;cases y;simp_all
    · rintro rfl;exact ⟨rfl,rfl,rfl⟩
  · simp only [rowSame,gAnd,e.2,p.2,q.2];omega

def searching {α:Type} (cmp:α→WithGates Bool) (xs:List α) :=
  let test:=fun x=>(⟨!(cmp x).result,(cmp x).gates+1⟩ : WithGates Bool)
  let all:=checkAll test xs 0
  (⟨!all.result,all.gates+1⟩ : WithGates Bool)

theorem found {α:Type} (cmp:α→WithGates Bool) (xs:List α) (g:ℕ) (h:∀x∈xs,(cmp x).gates≤g) :
    (searching cmp xs).result=xs.any (fun x=>(cmp x).result) ∧ (searching cmp xs).gates≤xs.length*(g+1)+1:=by
  let test:=fun x=>(⟨!(cmp x).result,(cmp x).gates+1⟩ : WithGates Bool)
  have chk:=check_all test xs 0 (g+1) (fun x hx=>Nat.add_le_add_right (h x hx) 1)
  refine ⟨?_,Nat.add_le_add_right (by simpa using chk.2) 1⟩
  change (!((checkAll test xs 0).result)) = _
  rw [chk.1];change (!(xs.all (fun x=> !(cmp x).result))) = _
  exact List.any_eq_not_all_not.symm

def distinctRows (ids:n≤2^v) (B:ℕ) : List (Record n)→WithGates (List (Record n))
  | []=>⟨[],0⟩
  | x::xs=>
    let tail:=distinctRows ids B xs
    let seen:=searching (rowSame ids B x) xs
    ⟨if seen.result then tail.result else x::tail.result,tail.gates+seen.gates+1⟩

theorem distinct_rows (ids:n≤2^v) (B:ℕ) (xs:List (Record n)) (valid:∀x∈xs,recordBound B x) :
    (distinctRows ids B xs).result=xs.dedup ∧ (distinctRows ids B xs).gates≤xs.length^2*(6*v+6*B+6):=by
  induction xs with
  | nil=>exact ⟨rfl,Nat.zero_le _⟩
  | cons x xs ih=>
    have ok:=valid x List.mem_cons_self
    have rest (y)(hy:y∈xs):recordBound B y:=valid y (List.mem_cons_of_mem _ hy)
    have tail:=ih rest
    let cmp:=rowSame ids B x
    have hs:=found cmp xs (6*v+6*B+3) (fun y hy=>(row_same ids B x y ok (rest y hy)).2.le)
    have hit:(searching cmp xs).result=true ↔ x∈xs:=by
      rw [hs.1,List.any_eq_true]
      constructor
      · rintro ⟨y,hy,s⟩
        change (rowSame ids B x y).result=true at s
        rw [(row_same ids B x y ok (rest y hy)).1,decide_eq_true_eq] at s;exact s ▸ hy
      · intro yes;exact ⟨x,yes,by change (rowSame ids B x x).result=true;rw [(row_same ids B x x ok ok).1];simp⟩
    constructor
    · change (if (searching cmp xs).result then _ else _)=_
      by_cases yes:x∈xs
      · rw [if_pos (hit.mpr yes),List.dedup_cons_of_mem yes,tail.1]
      · rw [if_neg (fun z=>yes (hit.mp z)),List.dedup_cons_of_notMem yes,tail.1]
    · change (distinctRows ids B xs).gates+(searching cmp xs).gates+1≤_
      apply (Nat.add_le_add_right (Nat.add_le_add tail.2 hs.2) 1).trans
      rw [List.length_cons];ring_nf;omega

def lookupSelected (ids:n≤2^v) (B:ℕ) (xs:List (Record n)) (edges:List (Edge n)) :=
  let choose:=fun x:Record n=> searching (edgeSame ids x.edge) edges
  let stored:=gateFilter choose xs
  let out:=distinctRows ids B stored.result
  (⟨out.result,stored.gates+out.gates⟩ : WithGates (List (Record n)))

theorem lookup_selected (ids:n≤2^v) (B:ℕ) (xs:List (Record n)) (edges:List (Edge n)) (valid:∀x∈xs,recordBound B x) :
    let z:=lookupSelected ids B xs edges
    z.result=(xs.filter (fun x=>x.edge∈edges.toFinset)).dedup ∧
      z.gates≤xs.length*(edges.length*(6*v+2)+1)+xs.length^2*(6*v+6*B+6) := by
  intro z
  let choose:=fun x:Record n=>searching (edgeSame ids x.edge) edges
  have each (x:Record n):=found (edgeSame ids x.edge) edges (6*v+1) (fun y _=>(edge_same ids _ _).2.le)
  have filtered:=gate_filter choose xs (edges.length*(6*v+2)+1) (fun x _=>(each x).2)
  let keep:=gateFilter choose xs
  have eq:keep.result=xs.filter (fun x=>x.edge∈edges.toFinset):=by
    apply filtered.1.trans
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    rw [show (choose x).result=_ from (each x).1,List.any_eq_true,decide_eq_true_eq,List.mem_toFinset]
    simp [edge_same]
  have ded:=distinct_rows ids B keep.result (fun y h=>valid _ (List.mem_filter.mp (eq ▸ h)).1)
  have len:keep.result.length≤xs.length:=eq ▸ List.length_filter_le _ _
  refine ⟨ded.1.trans (congrArg List.dedup eq),Nat.add_le_add filtered.2 (ded.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len 2)))⟩

end MatchingPTAS.WeightBlocks
