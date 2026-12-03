import MatchingPTAS.WeightRouterTrueScore

/-! Register allocation for the actual scan of saved original rational labels.
All array traversals can use the supplied array in reverse index order. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n v w:ℕ}

def visitOriginal (ids:n≤2^v) (e:Edge n) (old:GateSpace (Word w×Word w)) (r:Record n) :
    GateSpace (Word w×Word w) :=
  let q:=originalWords w r
  let a:=old.run.result
  let cmp:=measuredCompare (wordRatio a) (wordRatio q.result)
  let same:=edgeSame ids r.edge e
  ⟨visitReport Record.edge ids e (originalWords w) old.run r,
   max old.peak (same.gates+cmp.peak+8*w+4)⟩

theorem visit_original_bound (ids:n≤2^v) (e:Edge n) (init:GateSpace (Word w×Word w))
    (xs:List (Record n)) (room:init.peak≤6*v+24*w+8) :
    let run:=xs.foldl (visitOriginal ids e) init
    run.run=xs.foldl (visitReport Record.edge ids e (originalWords w)) init.run ∧ run.peak≤6*v+24*w+8:=by
  induction xs generalizing init with
  | nil=>exact ⟨rfl,room⟩
  | cons r xs ih=>
    let q:=originalWords w r
    have cmp:=(measured_compare (wordRatio init.run.result) (wordRatio q.result)).2
    change (measuredCompare (wordRatio init.run.result) (wordRatio q.result)).peak≤8*(w+w)+3 at cmp
    have eq:=(edge_same ids r.edge e).2
    have next:(visitOriginal ids e init r).peak≤6*v+24*w+8:=by
      change max _ (_+_+8*w+4)≤_
      apply max_le room;change (edgeSame ids r.edge e).gates+
        (measuredCompare (wordRatio init.run.result) (wordRatio q.result)).peak+8*w+4≤_
      omega
    exact ih (visitOriginal ids e init r) next

def originalLookup (ids:n≤2^v) (e:Edge n) (w:ℕ) (xs:List (Record n)) :=
  xs.reverse.foldl (visitOriginal (w:=w) ids e) ⟨⟨(zero w,fromNat w 1),0⟩,2*w⟩

theorem original_lookup (ids:n≤2^v) (e:Edge n) (w:ℕ) (xs:List (Record n)) :
    let run:=originalLookup ids e w xs
    run.run=scanPhysicalReports Record.edge ids e (originalWords w) xs ∧ run.peak≤6*v+24*w+8:=
  visit_original_bound ids e _ xs.reverse (by dsimp;omega)

/-- Inside the lookup the existing accumulator remains live. During the
arithmetic update all three multiplications share its serial workspace. -/
def originalSum (ids:n≤2^v) (xs:List (Record n)) (w:ℕ) :
    List (Edge n)→Fraction→ℕ→GateSpace Fraction
  | [],x,spent=>⟨⟨x,spent⟩,2*x.width⟩
  | e::es,x,spent=>
    let read:=originalLookup ids e w xs
    let next:=extendInRegisters x read.run.result
    let tail:=originalSum ids xs w es next.result (spent+read.run.gates+next.gates)
    ⟨tail.run,max tail.peak (max (2*x.width+read.peak) (10*(x.width+w+1)+4))⟩

theorem original_sum (ids:n≤2^v) (xs:List (Record n)) (w U:ℕ) (es:List (Edge n)) (x:Fraction)
    (spent:ℕ) (fit:x.width+es.length*(w+1)≤U) (row:w≤U) :
    let z:=originalSum ids xs w es x spent
    let get:=fun e=>scanPhysicalReports Record.edge ids e (originalWords w) xs
    z.run=scanScore get es x spent ∧ z.peak≤26*U+6*v+8:=by
  induction es generalizing x spent with
  | nil=>exact ⟨rfl,by simp only [List.length_nil,Nat.zero_mul,Nat.add_zero] at fit;change 2*x.width≤_;omega⟩
  | cons e es ih=>
    let read:=originalLookup ids e w xs
    let y:=extendInRegisters x read.run.result
    have ⟨eq,work⟩:=original_lookup ids e w xs
    have width:y.result.width=x.width+w+1:=rfl
    rw [List.length_cons,Nat.add_mul,Nat.one_mul] at fit
    have fits:y.result.width+es.length*(w+1)≤U:=by rw [width];omega
    obtain ⟨out,safe⟩:=ih y.result (spent+read.run.gates+y.gates) fits
    constructor
    · change (originalSum ids xs w es y.result (spent+read.run.gates+y.gates)).run=_
      rw [out];change scanScore _ es _ _=scanScore _ (_::_) _ _
      simp only [scanScore, y,read,eq]
    · change max _ (max (2*x.width+read.peak) (10*(x.width+w+1)+4))≤_
      apply max_le safe;apply max_le
      · change read.peak≤_ at work;omega
      · omega
end MatchingPTAS.WeightBlocks
