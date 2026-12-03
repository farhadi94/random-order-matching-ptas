import MatchingPTAS.ImprovementExchange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! # An executable, ID-tie-broken optimum for a small labeled edge array -/
namespace MatchingPTAS.Resources
open Improvement
variable {n : ℕ}

private def code (e : Edge n) : Fin (n*n) := finProdFinEquiv (e.lo,e.hi)

private theorem code_inj : Function.Injective (code (n:=n)) := by
  intro e f h
  have he := finProdFinEquiv.injective h
  exact Edge.ext (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- Sort only the supplied edges, by their two physical endpoint IDs. -/
def edgeArray (B : Finset (Edge n)) : List (Edge n) :=
  letI : LinearOrder (Edge n) := LinearOrder.lift' (code (n:=n)) code_inj
  B.sort (· ≤ ·)

@[simp] theorem mem_edgeArray {B : Finset (Edge n)} {e : Edge n} :
    e ∈ edgeArray B ↔ e∈B := by simp [edgeArray]

@[simp] theorem length_edgeArray (B : Finset (Edge n)) : (edgeArray B).length = B.card := by
  simp [edgeArray]

def compatible (e f : Edge n) : Prop :=
  e=f ∨ (e.lo≠f.lo ∧ e.lo≠f.hi ∧ e.hi≠f.lo ∧ e.hi≠f.hi)

instance (e f : Edge n) : Decidable (compatible e f) := inferInstanceAs
  (Decidable (e=f ∨ (e.lo≠f.lo ∧ e.lo≠f.hi ∧ e.hi≠f.lo ∧ e.hi≠f.hi)))

/-- There is no scan of the ambient vertex set: compare only endpoints in S. -/
def clean (S : Finset (Edge n)) : Prop := ∀e∈S,∀f∈S,compatible e f

instance (S : Finset (Edge n)) : Decidable (clean S) :=
  inferInstanceAs (Decidable (∀e∈S,∀f∈S,compatible e f))

theorem clean_iff (S : Finset (Edge n)) : clean S ↔ IsMatching S := by
  constructor
  · intro h v e he f hf hev hfv
    rcases h e he f hf with eq | ⟨ll,lh,hl,hh⟩
    · exact eq
    · rcases hev with rfl|rfl <;> rcases hfv with eq|eq <;> contradiction
  · intro hm e he f hf
    by_cases h : e=f
    · exact .inl h
    · right
      exact ⟨fun eq => h (hm e.lo e he f hf (.inl rfl) (.inl eq)),
        fun eq => h (hm e.lo e he f hf (.inl rfl) (.inr eq)),
        fun eq => h (hm e.hi e he f hf (.inr rfl) (.inl eq)),
        fun eq => h (hm e.hi e he f hf (.inr rfl) (.inr eq))⟩

def maskSet {m : ℕ} (label : Fin m → Edge n) (c : Fin (2^m)) : Finset (Edge n) :=
  (Finset.univ.filter fun i => (finFunctionFinEquiv.symm c : Fin m → Fin 2) i = 1).image label

theorem maskSet_covers {m : ℕ} (label : Fin m → Edge n) (S : Finset (Edge n))
    (listed : ∀e∈S,∃i,label i=e) : ∃c,maskSet label c = S := by
  let f (i : Fin m) : Fin 2 := if label i ∈ S then 1 else 0
  refine ⟨finFunctionFinEquiv f,?_⟩
  ext e
  simp only [maskSet,Equiv.symm_apply_apply,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩; by_contra hn; simp [f,hn] at hi
  · intro he; obtain ⟨i,rfl⟩ := listed e he
    exact ⟨i,by simp [f,he],rfl⟩

/-- Descend through mask IDs, retaining just the best feasible candidate so far. -/
def inspect {m : ℕ} (label : Fin m → Edge n) (w : Edge n → ℕ)
    (k : ℕ) (hk : k≤2^m) (best : Finset (Edge n)) : Finset (Edge n) :=
  match k with
  | 0 => best
  | k+1 =>
    let S := maskSet label ⟨k,hk⟩
    inspect label w k (by omega) (if clean S ∧ value w best < value w S then S else best)

theorem inspect_spec {m : ℕ} (label : Fin m → Edge n) (w : Edge n → ℕ)
    (B : Finset (Edge n)) (inside : ∀i,label i∈B) (k : ℕ) (hk : k≤2^m)
    (best : Finset (Edge n)) (fe : Feasible B best) :
    let res := inspect label w k hk best
    Feasible B res ∧ value w best ≤ value w res ∧
      ∀ c : Fin (2^m), c.val<k → clean (maskSet label c) → value w (maskSet label c) ≤ value w res := by
  induction k generalizing best with
  | zero => exact ⟨fe,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    let c : Fin (2^m) := ⟨k,hk⟩
    let S := maskSet label c
    let new := if clean S ∧ value w best < value w S then S else best
    have feasible : Feasible B new := by
      dsimp only [new]; split
      · rename_i h
        exact ⟨fun e he => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he; exact inside i,(clean_iff S).mp h.1⟩
      · exact fe
    obtain ⟨hfe,inc,major⟩ := ih (by omega) new feasible
    refine ⟨hfe,le_trans ?_ inc,?_⟩
    · dsimp only [new]; split <;> rename_i h
      · exact h.2.le
      · exact le_rfl
    · intro j hj good
      by_cases small : j.val<k
      · exact major _ small good
      · have eq : j=c := Fin.ext (by dsimp [c]; omega)
        subst j
        apply le_trans _ inc
        change value w S ≤ value w new
        unfold new
        split
        · exact le_rfl
        · rename_i h
          exact Nat.le_of_not_gt (fun hl => h ⟨good,hl⟩)

def localOpt (E : Finset (Edge n)) (w : Edge n → ℕ) :=
  let xs := edgeArray E
  inspect xs.get w (2^xs.length) le_rfl ∅

theorem localOpt_spec (E : Finset (Edge n)) (w : Edge n → ℕ) :
    Feasible E (localOpt E w) ∧
    ∀ M, Feasible E M → value w M ≤ value w (localOpt E w) := by
  let xs := edgeArray E
  have inside (i : Fin xs.length) : xs.get i ∈ E := mem_edgeArray.mp (List.get_mem xs i)
  obtain ⟨fe,_,best⟩ := inspect_spec xs.get w E inside (2^xs.length) le_rfl ∅ ⟨Finset.empty_subset _,isMatching_empty⟩
  refine ⟨fe,?_⟩
  intro M hm
  obtain ⟨c,hc⟩ := maskSet_covers xs.get M (fun e he =>
    List.mem_iff_get.mp (mem_edgeArray.mpr (hm.1 he)))
  have good := (clean_iff M).mpr hm.2
  rw [←hc] at good ⊢
  exact best c c.isLt good

/-- Equal weights on the supplied array give the identical tie-broken answer. -/
theorem localOpt_congr (E : Finset (Edge n)) (w w' : Edge n → ℕ) (eq : ∀e∈E,w e=w' e) :
    localOpt E w = localOpt E w' := by
  let xs := edgeArray E
  have sub (c : Fin (2^xs.length)) : maskSet xs.get c ⊆ E := by
    intro e he; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeArray.mp (List.get_mem xs i)
  have val (S) (h : S ⊆ E) : value w S = value w' S := Finset.sum_congr rfl (fun e he => eq e (h he))
  have inv (k : ℕ) (h : k≤2^xs.length) (best) (inside : best ⊆ E) :
      inspect xs.get w k h best = inspect xs.get w' k h best := by
    induction k generalizing best with
    | zero => rfl
    | succ k ih =>
      rw [inspect,inspect,val best inside,val _ (sub _)]
      apply ih
      split
      · exact sub _
      · exact inside
  exact inv _ le_rfl ∅ (Finset.empty_subset _)

end MatchingPTAS.Resources
