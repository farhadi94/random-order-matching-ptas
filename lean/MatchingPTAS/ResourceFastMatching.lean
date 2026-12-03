import MatchingPTAS.ResourceBankEOF
import MatchingPTAS.ResourceSparseRule
import MatchingPTAS.ResourceDecoderCost

/-! # Bounded-array matching guards and an equivalent physical stream decoder

Test actual list elements with List.all. No Decidable instance for a universally
quantified graph predicate can request an enumeration of all possible edges.
-/
namespace MatchingPTAS.Resources
open Improvement
variable {n : ℕ}

def cleanArray (S : Finset (Edge n)) : Bool :=
  let xs := edgeArray S
  xs.all (fun e=>xs.all (fun f=>decide (compatible e f)))

theorem cleanArray_spec (S : Finset (Edge n)) : cleanArray S=true ↔ clean S := by
  simp [cleanArray,List.all_eq_true,clean]

def maskSearch {m : ℕ} (label : Fin m→Edge n) (w : Edge n→ℕ) (k : ℕ) (h : k≤2^m)
    (best : Finset (Edge n)) : Finset (Edge n) :=
  match k with
  | 0 => best
  | k+1 =>
    let S := maskSet label ⟨k,h⟩
    maskSearch label w k (by omega) (if cleanArray S && decide (value w best<value w S) then S else best)

theorem maskSearch_eq {m : ℕ} (label : Fin m→Edge n) (w : Edge n→ℕ) (k : ℕ) (h : k≤2^m)
    (best : Finset (Edge n)) : maskSearch label w k h best=inspect label w k h best := by
  induction k generalizing best with
  | zero => rfl
  | succ k ih =>
    rw [maskSearch,ih,inspect]
    simp only [Bool.and_eq_true,cleanArray_spec,decide_eq_true_eq]

def fastOpt (E : Finset (Edge n)) (w : Edge n→ℕ) : Finset (Edge n) :=
  let xs := edgeArray E
  maskSearch xs.get w (2^xs.length) le_rfl ∅

@[simp] theorem fastOpt_eq (E : Finset (Edge n)) (w : Edge n→ℕ) : fastOpt E w=localOpt E w := maskSearch_eq ..

def closedArray (M : Finset (Edge n)) (s : Finset (Fin n)) : Bool :=
  decide ((M.filter (fun e => e.lo∈s ↔ e.hi∈s)).card = M.card)

theorem closedArray_spec (M : Finset (Edge n)) (s : Finset (Fin n)) :
    closedArray M s=true ↔ ∀e∈M,e.lo∈s ↔ e.hi∈s := by
  rw [closedArray,decide_eq_true_eq]
  exact ⟨fun eq=>Finset.filter_eq_self.mp (Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) eq.ge),
    fun h=>congrArg Finset.card (Finset.filter_eq_self.mpr h)⟩

def checkRegion (B M : Finset (Edge n)) (w : Edge n→ℕ) (s : Finset (Fin n)) : Bool :=
  closedArray M s && decide (value w (inducedEdges M s)<value w (fastOpt (inducedEdges B s) w))

theorem checkRegion_eq (B M : Finset (Edge n)) (w : Edge n→ℕ) (s : Finset (Fin n)) :
    checkRegion B M w s=decide (offersGain B M w s) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [checkRegion,Bool.and_eq_true,closedArray_spec,decide_eq_true_eq,fastOpt_eq,offersGain]

def fastFind (B M : Finset (Edge n)) (w : Edge n→ℕ) (L : ℕ) :=
  (firstPassing (fun c=>checkRegion B M w (region n L c)) ((n+1)^L) le_rfl).map (region n L)

@[simp] theorem fastFind_eq (B M : Finset (Edge n)) (w : Edge n→ℕ) (L : ℕ) :
    fastFind B M w L=findRegion B M w L := by simp only [fastFind,checkRegion_eq,findRegion]

def fastInstall (B M : Finset (Edge n)) (w : Edge n→ℕ) (s : Finset (Fin n)) :=
  M.filter (fun e=>e.lo∉s) ∪ fastOpt (inducedEdges B s) w

@[simp] theorem fastInstall_eq (B M : Finset (Edge n)) (w : Edge n→ℕ) (s : Finset (Fin n)) :
    fastInstall B M w s=install B M w s := by simp only [fastInstall,fastOpt_eq,install]

def fastDecode (B : Finset (Edge n)) (w : Edge n→ℕ) (L fuel : ℕ) (M : Finset (Edge n)) :=
  match fuel with
  | 0 => M
  | j+1 => match fastFind B M w L with
      | none => M
      | some s => fastDecode B w L j (fastInstall B M w s)

theorem fastDecode_eq (B : Finset (Edge n)) (w : Edge n→ℕ) (L fuel : ℕ) (M : Finset (Edge n)) :
    fastDecode B w L fuel M=decode B w L fuel M := by
  induction fuel generalizing M with
  | zero => rfl
  | succ j ih =>
    cases h : findRegion B M w L <;> simp only [fastDecode,fastFind_eq,decode,h,fastInstall_eq,ih]

/-- Retain the same visible outputs on the physical stream, with the
operational bounded-array decoder at EOF. -/
noncomputable def fastArchive {k cap} (select : Bank n k cap→Fin k→Record n→Bool)
    (units : Record n→ℕ) (L W : ℕ) : OnePass n where
  State := Bank n k cap
  start := PMF.pure (emptyBank n k cap)
  step := fun s e=>PMF.pure (bankWrite select s e)
  finish := fun s=>PMF.pure (fastDecode (retainedGraph s) (retainedWeight s units) L (W*n) ∅)

theorem fastArchive_eq {k cap} (select : Bank n k cap→Fin k→Record n→Bool)
    (units : Record n→ℕ) (L W : ℕ) : fastArchive select units L W=archiveMachine select units L W := by
  simp only [fastArchive,fastDecode_eq,archiveMachine,finishBank]

/-- The transient list for checking closure has M.card entries. During a
mask check one array of at most L² edges is built and reused by both List.all
loops (at most L^4 pair checks). No ambient vertex or edge array is built. -/
theorem guard_work (B M : Finset (Edge n)) (s : Finset (Fin n)) (L : ℕ) (size : s.card≤L)
    {S : Finset (Edge n)} (sub : S ⊆ inducedEdges B s) :
    (edgeArray M).length=M.card ∧ (edgeArray S).length≤L^2 ∧
      (edgeArray S).length*(edgeArray S).length≤(L^2)*(L^2) ∧ (inducedEdges B s).card ≤ L^2 := by
  have lc := (induced_card B s).trans (Nat.pow_le_pow_left size 2)
  have rows := (Finset.card_le_card sub).trans lc
  simpa only [length_edgeArray] using And.intro (rfl : M.card=M.card) ⟨rows,Nat.mul_le_mul rows rows,lc⟩

/-- Starting from physical arrays for B and M, a full pass can check the
closure guard and form both induced subsets. The closure filter's temporary
output is bounded by the retained incumbent. The two induced outputs are
bounded by L² each, independently of the ambient vertex universe. -/
theorem probe_scans (B M : Finset (Edge n)) (s : Finset (Fin n)) (L : ℕ) (size : s.card≤L) :
    (M.filter (fun e=>e.lo∈s ↔ e.hi∈s)).card + (inducedEdges B s).card + (inducedEdges M s).card
        ≤ M.card+2*(L^2) ∧
    (edgeArray M).length+(edgeArray B).length+(edgeArray M).length = B.card+2*M.card := by
  have boundB := (induced_card B s).trans (Nat.pow_le_pow_left size 2)
  have boundM := (induced_card M s).trans (Nat.pow_le_pow_left size 2)
  have cap := Finset.card_filter_le M (fun e : Edge n=>e.lo∈s ↔ e.hi∈s)
  simp only [length_edgeArray]
  omega

/-- Use fastOpt within each rooted view as well as at EOF. -/
def finiteAnswer (es : List (Edge n)) (M : Finset (Edge n)) (w : Edge n→ℕ) (z : Fin n→Bool)
    (L : ℕ) (e : Edge n) : Bool :=
  let s := layers (activeEdges es z) e.lo L
  if s.card≤L ∧ s.filter (fun u=>z u=true)=s ∧ closedArray M s then
    decide (e∈fastOpt (inducedEdges es.toFinset s) w)
  else decide (e∈M)

@[simp] theorem finiteAnswer_eq (es : List (Edge n)) (M : Finset (Edge n)) (w : Edge n→ℕ) (z : Fin n→Bool)
    (L : ℕ) (e : Edge n) : finiteAnswer es M w z L e=edgeAnswer es M w z L e := by
  simp only [finiteAnswer,fastOpt_eq,closedArray_spec,edgeAnswer,Finset.filter_eq_self]

def finiteOutput (es : List (Edge n)) (w : Edge n→ℕ) (L : ℕ) (M : Finset (Edge n)) :
    List (Fin n→Bool)→Finset (Edge n)
  | [] => M
  | z::zs => finiteOutput es w L ((es.filter (finiteAnswer es M w z L)).toFinset) zs

theorem finiteOutput_eq (es : List (Edge n)) (w : Edge n→ℕ) (L : ℕ) (M : Finset (Edge n)) (zs : List (Fin n→Bool)) :
    finiteOutput es w L M zs=sparseOutput es w L M zs := by
  induction zs generalizing M with
  | nil => rfl
  | cons z zs ih => simp [finiteOutput,sparseOutput,sparseRound,ih]

def finiteQuery (es : List (Edge n)) (w : Edge n→ℕ) (zs : List (Fin n→Bool)) (L : ℕ)
    (v : Fin n) (e : Edge n) : Bool :=
  decide (e∈finiteOutput (readView es v (zs.length*(L+1)+1)) w L ∅ zs)

theorem finiteQuery_correct (es : List (Edge n)) (w : Edge n→ℕ) (zs : List (Fin n→Bool)) (L : ℕ)
    (v : Fin n) (e : Edge n) (inc : e.Incident v) :
    finiteQuery es w zs L v e=true ↔ e∈seedOutput es.toFinset w L ∅ zs := by
  simpa only [finiteQuery,finiteOutput_eq,sparseQuery] using sparseQuery_correct es w zs L v e inc

end MatchingPTAS.Resources
