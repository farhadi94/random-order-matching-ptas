import MatchingPTAS.ResourceFastMatching
import MatchingPTAS.ResourceTraining
import MatchingPTAS.ResourceBankStorage

/-! # Materialized arrays for per-stage counters and the causal archive controller

The array implementation stores the current state explicitly. It need not
retain a chain of functional updates or the original dense candidate stream.
-/
namespace MatchingPTAS.Resources
variable {n k cap : ℕ}

def offerArray (score load : Vector ℤ n) (e : Edge n) : Vector ℤ n :=
  (load.set e.lo.val (load[e.lo.val]+score[e.hi.val]) e.lo.isLt).set e.hi.val
    (load[e.hi.val]+score[e.lo.val]) e.hi.isLt

theorem offerArray_eq (score load : Vector ℤ n) (e : Edge n) (v : Fin n) :
    (offerArray score load e)[v.val] =
      offerNeighbor (fun i : Fin n=>score[i.val]) (fun i : Fin n=>load[i.val]) e v := by
  rw [offerNeighbor_eq];simp only [offerArray,Vector.getElem_set,neighborTerm]
  have ne := Fin.ne_of_lt e.lt
  have rev : e.hi.val≠e.lo.val := Nat.ne_of_gt e.lt
  by_cases h : v=e.lo
  · subst v;simp [rev]
  · by_cases hh : v=e.hi
    · subst v;simp [Ne.symm ne]
    · have lo : e.lo.val≠v.val := fun eq=>h (Fin.ext eq.symm)
      have hi : e.hi.val≠v.val := fun eq=>hh (Fin.ext eq.symm)
      simp [h,hh,lo,hi]

def maskedArrayWrite (keep : Fin n→Bool) (score load : Vector ℤ n) (e : Edge n) : Vector ℤ n :=
  if keep e.lo && keep e.hi then offerArray score load e else load

theorem maskedArray_fold (keep : Fin n→Bool) (score load : Vector ℤ n) (js : List (Edge n)) :
    (fun i : Fin n=>(js.foldl (maskedArrayWrite keep score) load)[i.val]) =
    js.foldl (fun l e=>if keep e.lo && keep e.hi then offerNeighbor (fun i : Fin n=>score[i.val]) l e else l)
      (fun i : Fin n=>load[i.val]) := by
  induction js generalizing load with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons,maskedArrayWrite]
    split
    · rw [ih]; congr 1;funext i;exact offerArray_eq score load e i
    · exact ih _

/-- One fixed vector of n counter slots suffices, updated twice per accepted
candidate. The bound is valid on every prefix of the candidate interval. -/
theorem maskedArray_score (keep : Fin n→Bool) (score : Vector ℤ n) (js : List (Edge n)) (v : Fin n) :
    (js.foldl (maskedArrayWrite keep score) (Vector.replicate n 0))[v.val] =
      scanNeighbors (fun i : Fin n=>score[i.val]) (js.filter (fun e=>keep e.lo && keep e.hi)) v := by
  have h := congrFun (maskedArray_fold keep score (Vector.replicate n 0) js) v
  rw [←activeScan_eq];simpa [activeScan] using h

def materialBank (b : Vector (Box (Record n) cap) k) : Bank n k cap := fun j=>b[j.val]

def vectorBankWrite (select : Bank n k cap→Fin k→Record n→Bool) (b : Vector (Box (Record n) cap) k)
    (x : Record n) := Vector.ofFn (bankWrite select (materialBank b) x)

theorem vectorBank_fold (select : Bank n k cap→Fin k→Record n→Bool) (xs : List (Record n))
    (b : Vector (Box (Record n) cap) k) :
    materialBank (xs.foldl (vectorBankWrite select) b) = xs.foldl (bankWrite select) (materialBank b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons,ih];congr 1
    funext i;simp [materialBank,vectorBankWrite]

/-- Concrete fixed-width controller state. At EOF all output weights and
candidate blocks are read back solely from the stored physical records. -/
noncomputable def arrayMachine (select : Bank n k cap→Fin k→Record n→Bool)
    (units : Record n→ℕ) (L W : ℕ) : OnePass n where
  State := Vector (Box (Record n) cap) k
  start := PMF.pure (Vector.ofFn (emptyBank n k cap))
  step := fun b x=>PMF.pure (vectorBankWrite select b x)
  finish := fun b=>PMF.pure (fastDecode (retainedGraph (materialBank b)) (retainedWeight (materialBank b) units) L (W*n) ∅)

theorem vector_read (select : Bank n k cap→Fin k→Record n→Bool)
    (units : Record n→ℕ) (L W : ℕ) (xs : List (Record n)) (b : Vector (Box (Record n) cap) k) :
    (arrayMachine select units L W).read (PMF.pure b) xs = PMF.pure (xs.foldl (vectorBankWrite select) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (arrayMachine select units L W).read ((PMF.pure b).bind (fun s=>PMF.pure (vectorBankWrite select s x))) xs = _
    rw [PMF.pure_bind];exact ih _


/-- The materialized vector machine with bounded matching guards has precisely
the same EOF law as the mathematical archive controller on every input order. -/
theorem vector_on_stream (select : Bank n k cap→Fin k→Record n→Bool)
    (units : Record n→ℕ) (L W : ℕ) (xs : List (Record n)) :
    let A := arrayMachine select units L W
    (A.read A.start xs).bind A.finish =
      PMF.pure (finishBank (xs.foldl (bankWrite select) (emptyBank n k cap)) units L W) := by
  dsimp only
  change ((arrayMachine select units L W).read (PMF.pure (Vector.ofFn (emptyBank n k cap))) xs).bind _=_
  rw [vector_read]
  change (PMF.pure _).bind (fun b : Vector (Box (Record n) cap) k=>PMF.pure (fastDecode (retainedGraph (materialBank b)) (retainedWeight (materialBank b) units) L (W*n) ∅)) = _
  rw [PMF.pure_bind]
  have init : materialBank (Vector.ofFn (emptyBank n k cap)) = emptyBank n k cap := by
    funext i;simp [materialBank]
  rw [fastDecode_eq,vectorBank_fold,init]
  rfl


/-- Tight bit encoding of the completed physical-vector buffer state. B
bounds only the observed input records and is absent from all machine steps. -/
def BoundedVector (n k cap B : ℕ) :=
  {v : Vector (Box (Record n) cap) k // ∀j,∀x∈(materialBank v j).rows,recordBound B x}

def vectorEncode {B v : ℕ} (labels : n≤2^v) (buf : BoundedVector n k cap B) :=
  encodeBank labels (B:=B) (show boundedBank n k cap B from ⟨materialBank buf.1,buf.2⟩)

theorem vectorEncode_injective {B v : ℕ} (labels : n≤2^v) :
    Function.Injective (vectorEncode (k:=k) (cap:=cap) (B:=B) labels) := by
  intro x y h
  have eq := encodeBank_injective labels h
  have rows : materialBank x.1=materialBank y.1 := congrArg Subtype.val eq
  apply Subtype.ext;apply Vector.ext;intro i hi
  exact congrFun rows ⟨i,hi⟩

theorem vector_buffer_fits {B : ℕ} (select : Bank n k cap→Fin k→Record n→Bool) (xs : List (Record n))
    (hp : ∀x∈xs,recordBound B x) :
    ∃b : BoundedVector n k cap B,b.1=xs.foldl (vectorBankWrite select) (Vector.ofFn (emptyBank n k cap)) := by
  obtain ⟨f,eq⟩ := actual_bank_fits select xs hp
  refine ⟨⟨_,?_⟩,rfl⟩
  have init : materialBank (Vector.ofFn (emptyBank n k cap))=emptyBank n k cap := by funext j;simp [materialBank]
  rw [vectorBank_fold,init,←eq]
  exact f.2

end MatchingPTAS.Resources
