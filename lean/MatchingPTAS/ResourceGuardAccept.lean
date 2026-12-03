import MatchingPTAS.ResourceGridControl
import MatchingPTAS.ResourceActions

/-! # Precision never discards a structurally live physical path -/
namespace MatchingPTAS.Resources
open SamplingDriver
variable {n k cap b D A U S w : ℕ}

private theorem checkR {a : Vector ℚ n} (g : GridArray D U a) (pd : 0<D) (d : D<2^w) (u : U<2^w) :
    ratsOK w a=true := decide_eq_true (fun j=>(g j).check pd d u)
private theorem checkN {a : Vector ℕ n} (g : WordArray S a) (s : S<2^w) :
    wordsOK w a=true := decide_eq_true (fun j=>(g j).trans_lt s)
private theorem checkS {p : State n} (g : GridSnap D U S p) (pd : 0<D) (d : D<2^w)
    (u : U<2^w) (s : S<2^w) : snapOK w p=true := Bool.and_eq_true_iff.mpr ⟨checkR g.1 pd d u,checkN g.2 s⟩

theorem grid_guard (f : Frame n k cap b) (g : GridFrame D A U S f) (pd : 0<D)
    (d : D<2^w) (a : A<2^w) (u : U<2^w) (s : S<2^w) : frameGuard w f=true ↔ Structural f := by
  constructor
  · intro ok j;obtain ⟨_,_,h,z⟩:=(of_decide_eq_true ok) j;exact ⟨h,z⟩
  · intro live;apply decide_eq_true;intro j
    obtain ⟨one,p⟩:=g j
    refine ⟨?_,?_,live j⟩
    · cases eq : f.scratch[j.val] with
      | reference st buf=>
        rw [eq] at one
        exact Bool.and_eq_true_iff.mpr ⟨checkS one pd d u s,Bool.and_eq_true_iff.mpr ⟨checkR (GridArray.zero D U) pd d u,checkR (GridArray.zero D U) pd d u⟩⟩
      | frozen st=>
        rw [eq] at one
        exact Bool.and_eq_true_iff.mpr ⟨checkS one pd d u s,Bool.and_eq_true_iff.mpr ⟨checkR (GridArray.zero D U) pd d u,checkR (GridArray.zero D U) pd d u⟩⟩
      | candidates st T x y=>
        rw [eq] at one
        exact Bool.and_eq_true_iff.mpr ⟨checkS one.1 pd d u s,Bool.and_eq_true_iff.mpr ⟨checkR one.2.1 pd d a,checkR one.2.2 pd d u⟩⟩
      | degrees st T x y=>
        rw [eq] at one
        exact Bool.and_eq_true_iff.mpr ⟨checkS one.1 pd d u s,Bool.and_eq_true_iff.mpr ⟨checkR one.2.1 pd d u,checkR one.2.2 pd d u⟩⟩
      | stopped=>have no:=(live j).1;rw [eq] at no;contradiction
    · cases z : f.policies[j.val] with
      | none=>rfl
      | some pol=>
        rw [z] at p
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (p.1.trans_lt s),checkN p.2 s⟩

/-- Raw unguarded execution of a fixed chronological operation, exposing the
frame immediately before either implementation would do its guard check. -/
noncomputable def rawFrameOp (code : CopyCode n k cap b) (o : Op (Window k) (Record n)) (s : Frame n k cap b) :=
  match o with
  | .boundary z=>enterWindow code z s
  | .arrival z r=>offerWindow code z s r

def clockCost : Op (Window k) (Record n)→ℕ
  | .boundary _=>0
  | .arrival ..=>1

def safeOp (code : CopyCode n k cap b) (D A S : ℕ) : Op (Window k) (Record n)→Prop
  | .boundary z=>Permitted code D A S z
  | .arrival ..=>True

theorem grid_step (code : CopyCode n k cap b) (o : Op (Window k) (Record n)) (s : Frame n k cap b)
    (old : GridFrame D A U S s) (per : safeOp code D A S o) (pd : 0<D) (da : D≤A)
    (f : Frame n k cap b) (hf : f∈(rawFrameOp code o s).support) :
    GridFrame D A (U+clockCost o*A) S f := by
  cases o with
  | boundary z=>simpa [clockCost] using grid_entry code z s per old hf
  | arrival z r=>
    obtain ⟨votes,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hf
    simpa [clockCost] using grid_physical code z s votes r old pd da

/-- Support of every raw frame after the given, possibly truncated, operation
list. The only source of growth is the number of physical arrivals. -/
theorem grid_path (code : CopyCode n k cap b) (ops : List (Op (Window k) (Record n))) (s : Frame n k cap b)
    (old : GridFrame D A U S s) (per : ∀o∈ops,safeOp code D A S o) (pd : 0<D) (da : D≤A)
    (f : Frame n k cap b) (hf : f∈(List.foldlM (fun s o=>rawFrameOp code o s) s ops).support) :
    GridFrame D A (U+(ops.map clockCost).sum*A) S f := by
  induction ops generalizing U s with
  | nil=>
    have eq:=(PMF.mem_support_pure_iff _ _).mp hf
    simpa [eq] using old
  | cons o os ih=>
    obtain ⟨t,ht,hf⟩:=(PMF.mem_support_bind_iff _ _ _).mp hf
    have one:=grid_step code o s old (per o (by simp)) pd da t ht
    have tail:=ih t one (fun x hx=>per x (by simp [hx])) hf
    simpa [Nat.add_mul,Nat.add_assoc] using tail

end MatchingPTAS.Resources
