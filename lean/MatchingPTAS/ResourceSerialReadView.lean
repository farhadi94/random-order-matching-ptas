import MatchingPTAS.ResourceSerialView
/-! # Serial realization of the entire rooted sample read
The evaluator writes just the passing edge rows in reverse order, then
reverses this capped list at the end to recover the exact original order. -/
namespace MatchingPTAS.Resources.Serial
def filterRows {n v} (ids : n≤2^v) (seen : Vertices n) :
    List (Edge n)→List (Edge n)→ℕ→WithGates (List (Edge n))
  | [],acc,spent=>⟨acc.reverse,spent⟩
  | x::xs,acc,spent=>
    let a:=readVertex ids seen x.lo
    let b:=readVertex ids seen x.hi
    let keep:=gAnd a.result b.result
    filterRows ids seen xs (if keep.result then x::acc else acc) (spent+a.gates+b.gates+keep.gates)

theorem filter_rows {n v} (ids : n≤2^v) (seen : Vertices n) (xs acc : List (Edge n)) (spent : ℕ) :
    (filterRows ids seen xs acc spent).result=acc.reverse++
      xs.filter (fun e=>decide (e.lo∈seen.rows.toFinset ∧ e.hi∈seen.rows.toFinset)) ∧
    (filterRows ids seen xs acc spent).gates≤spent+xs.length*(2*(n*(3*v))+1) := by
  induction xs generalizing acc spent with
  | nil=>simp [filterRows]
  | cons e xs ih=>
    obtain ⟨left,lc⟩:=read_vertex ids seen e.lo
    obtain ⟨right,rc⟩:=read_vertex ids seen e.hi
    have eq : ((readVertex ids seen e.lo).result && (readVertex ids seen e.hi).result)=
        decide (e.lo∈seen.rows.toFinset ∧ e.hi∈seen.rows.toFinset):=by
      apply Bool.eq_iff_iff.mpr;simp [left,right]
    simp only [filterRows,gAnd,eq]
    obtain ⟨out,c⟩:=ih (if decide (e.lo∈seen.rows.toFinset ∧ e.hi∈seen.rows.toFinset) then e::acc else acc)
      (spent+(readVertex ids seen e.lo).gates+(readVertex ids seen e.hi).gates+1)
    constructor
    · rw [out,List.filter_cons]
      cases h:decide (e.lo∈seen.rows.toFinset ∧ e.hi∈seen.rows.toFinset) <;> simp [h]
    · refine c.trans ?_;rw [List.length_cons,Nat.add_mul];omega

def rootRows {n v} (ids : n≤2^v) (es : List (Edge n)) (origin : Fin n) (radius : ℕ) :=
  let seen:=grow ids es radius ⟨[origin],by simp⟩ 0
  filterRows ids seen.result es [] seen.gates

/-- The same list supplied to the actual estimator, with a uniform complexity
bound even when its reference graph has unbounded degree. -/
theorem root_rows {n v} (ids : n≤2^v) (es : List (Edge n)) (origin : Fin n) (radius : ℕ) :
    (rootRows ids es origin radius).result=readView es origin radius ∧
    (rootRows ids es origin radius).gates≤radius*(es.length*(4*(n*(3*v))+1))+es.length*(2*(n*(3*v))+1) ∧
    (rootRows ids es origin radius).result.length≤es.length := by
  obtain ⟨mask,work⟩:=grow_spec ids es radius origin
  let seen:=grow ids es radius ⟨[origin],by simp⟩ 0
  obtain ⟨rows,cost⟩:=filter_rows ids seen.result es [] seen.gates
  have output : (rootRows ids es origin radius).result=readView es origin radius := by
    change seen.result.rows.toFinset=_ at mask
    simpa only [rootRows,readView,List.reverse_nil,List.nil_append,mask,seen] using rows
  refine ⟨output,cost.trans (Nat.add_le_add_right work _),?_⟩
  rw [output];apply List.length_filter_le

end MatchingPTAS.Resources.Serial
