import MatchingPTAS.ResourceSerialFilters
import MatchingPTAS.ResourceSerialBoundaries
import MatchingPTAS.ResourceTableKernel

/-! # Paying for every Boolean oracle on one estimator support
Precompute answers on sublists of this support's physically sorted edges.
Any one coefficient uses only this table, even though the squared raw
coefficient contains multiple nested inclusion-exclusion sums. -/
namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def supports {n} (S : Finset (Edge n)) : List (Finset (Edge n)) :=
  (edgeArray S).sublists.map List.toFinset

theorem support_length {n} (S : Finset (Edge n)) : (supports S).length=2^S.card:=by simp [supports]

theorem support_member {n} (S A : Finset (Edge n)) : A∈supports S ↔ A⊆S:=by
  constructor
  · intro h
    obtain ⟨xs,hxs,rfl⟩:=List.mem_map.mp h
    have le:=List.mem_sublists.mp hxs
    intro e he;exact mem_edgeArray.mp (le.subset (List.mem_toFinset.mp he))
  · intro sub
    let xs:=(edgeArray S).filter (fun e=>decide (e∈A))
    have eq:xs.toFinset=A:=by ext e;simp [xs];tauto
    exact List.mem_map.mpr ⟨xs,List.mem_sublists.mpr (List.filter_sublist ..),eq⟩

def queryTable {n} (answer : Finset (Edge n)→WithGates Bool) (sets : List (Finset (Edge n))) :=
  sets.map (fun s=>(s,(answer s).result))

def queryWork {n} (answer : Finset (Edge n)→WithGates Bool) (sets : List (Finset (Edge n))) :=
  (sets.map (fun s=>(answer s).gates)).sum

def recalled {n} (table : List (Finset (Edge n)×Bool)) (s : Finset (Edge n)) :=
  ((table.find? (fun i=>decide (i.1=s))).map Prod.snd).getD false

theorem recalled_query {n} (answer : Finset (Edge n)→WithGates Bool) (sets : List (Finset (Edge n)))
    (s : Finset (Edge n)) (hs : s∈sets) : recalled (queryTable answer sets) s=(answer s).result := by
  induction sets with
  | nil=>simp at hs
  | cons x xs ih=>
    by_cases h:x=s
    · subst x;simp [recalled,queryTable]
    · have inn:=List.mem_cons.mp hs
      simpa [recalled,queryTable,List.find?_cons,h] using ih (inn.resolve_left (Ne.symm h))

theorem coefficient_local {n} (pol : ℕ→ℚ) (f g : Finset (Edge n)→ℚ) (K : ℕ) (S : Finset (Edge n))
    (same : ∀U⊆S,f U=g U) : tableCoeff pol f K S=tableCoeff pol g K S := by
  unfold tableCoeff coeff
  apply Finset.sum_congr rfl;intro t ht
  congr 2
  apply congrArg (fun z : ℚ=>z^2)
  unfold tableScore;apply Finset.sum_congr rfl;intro q hq
  congr 1
  unfold coeff;apply Finset.sum_congr rfl;intro j hj
  rw [same j ((Finset.mem_powerset.mp hj).trans ((Finset.mem_powerset.mp (Finset.mem_filter.mp hq).1).trans (Finset.mem_powerset.mp ht)))]

theorem queried_coefficient {n} (pol : ℕ→ℚ) (answer : Finset (Edge n)→WithGates Bool) (K D H : ℕ)
    (S : Finset (Edge n)) (size : S.card≤D) (cost : ∀s⊆S,(answer s).gates≤H) :
    let table:=queryTable answer (supports S)
    tableCoeff pol (fun s=>if recalled table s then 1 else 0) K S=
      tableCoeff pol (fun s=>if (answer s).result then 1 else 0) K S ∧
    queryWork answer (supports S)≤2^D*H := by
  intro table
  constructor
  · apply coefficient_local;intro s hs;rw [show recalled table s=_ from recalled_query answer _ s ((support_member ..).mpr hs)]
  · let sets:=supports S
    have bound (xs : List (Finset (Edge n))) (ok : ∀s∈xs,(answer s).gates≤H) :
        queryWork answer xs≤xs.length*H:=by
      induction xs with
      | nil=>simp [queryWork]
      | cons a xs ih=>
        have one:=ok a (List.mem_cons_self ..)
        have all:=ih (fun s hs=>ok s (List.mem_cons_of_mem _ hs))
        change (answer a).gates+queryWork answer xs≤_
        rw [List.length_cons,Nat.succ_mul];omega
    apply (bound sets (fun s hs=>cost s ((support_member ..).mp hs))).trans
    rw [show sets.length=2^S.card from support_length S]
    exact Nat.mul_le_mul_right H (Nat.pow_le_pow_right (by decide) size)

end MatchingPTAS.Resources.Serial
