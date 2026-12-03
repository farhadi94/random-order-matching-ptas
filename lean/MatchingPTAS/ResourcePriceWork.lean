import MatchingPTAS.ResourcePriceCallback
import MatchingPTAS.ResourceDecoderCost

/-! # Work of the concrete seed and grid predicate on one scored support

These counts refer to the recursive price evaluations and inspected matching
masks; the surrounding table algorithm accounts for the number of calls.
They apply even when the raw sampled support exceeds the fresh degree cutoff.
-/
namespace MatchingPTAS.Resources
open Finset Price Improvement
variable {n k cap b : ℕ}

theorem physicalOld_subset (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k)
    (box : Vector (Box (Record n) cap) k) (rs : List (Record n)) (T : Finset (Edge n)) :
    physicalOld r cs box rs T ⊆ T := by
  intro e he
  obtain ⟨x,hx,rfl⟩:=mem_image.mp (mem_filter.mp he).1
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (mem_filter.mp hx).1)).2

/-- Count one call at the current level. The grid formula asks for its
current vertex twice plus once at each end of each incident edge. -/
def gridCalls (B : Finset (Edge n)) : ℕ→Fin n→ℕ
  | 0=>fun _=>1
  | t+1=>fun v=>1+2*gridCalls B t v+∑e∈incidentEdges B v,(gridCalls B t v+gridCalls B t (otherEndpoint v e))

theorem gridCalls_le (B : Finset (Edge n)) (D t : ℕ) (small : B.card≤D) (v : Fin n) :
    gridCalls B t v≤(2*D+3)^t := by
  induction t generalizing v with
  | zero=>simp [gridCalls]
  | succ t ih=>
    let h:=(2*D+3)^t
    have x : 1≤h := Nat.one_le_pow _ _ (by omega)
    have bound:=Finset.sum_le_sum (s:=incidentEdges B v)
      (fun e _=>Nat.add_le_add (ih v) (ih (otherEndpoint v e)))
    have sz : (incidentEdges B v).card≤D := (Finset.card_filter_le _ _).trans small
    have sum : (∑e∈incidentEdges B v,(gridCalls B t v+gridCalls B t (otherEndpoint v e)))≤D*(h+h) := by
      apply bound.trans
      simpa [Finset.sum_const,h] using (Nat.mul_le_mul_right (h+h) sz)
    change _≤h*(2*D+3)
    change 1+2*gridCalls B t v+_≤_
    have cen:=Nat.mul_le_mul_left 2 (ih v)
    change 2*gridCalls B t v≤2*h at cen
    nlinarith only [sum,cen,x]

/-- At one applicable seed query, fastOpt enumerates the induced masks.
Absent the gate, finiteAnswer just checks incumbent membership. -/
def seedMasks (es : List (Edge n)) (M : Finset (Edge n)) (z : Fin n→Bool) (L : ℕ) (e : Edge n) :=
  let s:=layers (activeEdges es z) e.lo L
  if s.card≤L ∧ s.filter (fun u=>z u=true)=s ∧ closedArray M s then localMaskCost es.toFinset s else 0

def seedMaskWork (es : List (Edge n)) (w : Edge n→ℕ) (L : ℕ) (M : Finset (Edge n)) : List (Fin n→Bool)→ℕ
  | []=>0
  | z::zs=>(es.map (seedMasks es M z L)).sum+
    seedMaskWork es w L ((es.filter (finiteAnswer es M w z L)).toFinset) zs

theorem seedMaskWork_le (es : List (Edge n)) (w : Edge n→ℕ) (L : ℕ) (M : Finset (Edge n))
    (zs : List (Fin n→Bool)) (D : ℕ) (small : es.length≤D) :
    seedMaskWork es w L M zs ≤ zs.length*(D*2^D) := by
  have each (S : Finset (Edge n)) (z : Fin n→Bool) (e : Edge n) : seedMasks es S z L e≤2^D := by
    dsimp only [seedMasks];split
    · apply Nat.pow_le_pow_right (by decide)
      exact (card_filter_le _ _).trans ((List.toFinset_card_le es).trans small)
    · exact Nat.zero_le _
  induction zs generalizing M with
  | nil=>simp [seedMaskWork]
  | cons z zs ih=>
    have s (ys : List (Edge n)) : (ys.map (seedMasks es M z L)).sum≤ys.length*2^D := by
      induction ys with
      | nil=>simp
      | cons a as h=>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        exact (Nat.add_le_add (each M z a) h).trans_eq (Nat.add_comm ..)
    exact (Nat.add_le_add ((s es).trans (Nat.mul_le_mul_right _ small)) (ih _)).trans_eq (by simp only [List.length_cons];ring)

/-- Both the actual seed search and actual price recursion operate on
subgraphs of T. In particular the relevant edge counts use D=|T| even
when many other archived physical edges touch the same root. -/
theorem callback_core_work (r : TestRecipe k b) (χ : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (box : Vector (Box (Record n) cap) k) (units : Record n→ℕ)
    (rows : List (Record n)) (T : Finset (Edge n)) (D : ℕ) (fit : T.card≤D) (v : Fin n) :
    let w:=retainedWeight (fun j : Fin k=>box[j.val]) units
    let fresh:=trimRows T r.newCutoff
    let old:=trimRows (physicalOld r cs box rows fresh) r.oldCutoff
    let bits:=r.seedBits.map (markSide χ)
    let seed:=finiteOutput (edgeArray old) w r.seedLimit ∅ bits
    let B:=sampleView fresh seed (markSide χ r.cut)
    seedMaskWork (edgeArray old) w r.seedLimit ∅ bits≤r.seedBits.length*(D*2^D) ∧
      gridCalls B r.iterations v≤(2*D+3)^r.iterations := by
  intro w fresh old bits seed B
  have fs : fresh⊆T := filter_subset _ _
  have os : old⊆fresh := (filter_subset _ _).trans (physicalOld_subset r cs box rows fresh)
  have vs : B⊆fresh := filter_subset _ _
  refine ⟨?_,gridCalls_le B D _ ((card_le_card (vs.trans fs)).trans fit) v⟩
  have len : (edgeArray old).length≤D := by simpa using (card_le_card (os.trans fs)).trans fit
  simpa only [bits,List.length_map] using seedMaskWork_le (edgeArray old) w r.seedLimit ∅ bits D len

end MatchingPTAS.Resources
