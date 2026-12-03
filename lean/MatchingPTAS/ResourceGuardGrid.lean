import MatchingPTAS.ResourceFrameGuard
import MatchingPTAS.ResourceCumulative

/-! # A single public denominator for every update, including partial windows

Grid D U q records a possibly unreduced numerator. Keeping D fixed through
all windows means that one physical arrival can increase a coordinate by
at most one score bound, without any extra denominator growth. -/
namespace MatchingPTAS.Resources
open SamplingDriver
variable {n k cap b D U V A S : ℕ}

def OnGrid (D U : ℕ) (q : ℚ) := ∃z : ℤ,q=(z:ℚ)/D ∧ z.natAbs≤U
def GridArray (D U : ℕ) (a : Vector ℚ n) := ∀j : Fin n,OnGrid D U a[j.val]
def WordArray (S : ℕ) (a : Vector ℕ n) := ∀j : Fin n,a[j.val]≤S
def GridSnap (D U S : ℕ) (a : State n) := GridArray D U a.total ∧ WordArray S a.stamp

def GridSlot (D A U S : ℕ) : WorkSlot n cap→Prop
  | .reference p _ | .frozen p=>GridSnap D U S p
  | .candidates p _ weights loads=>GridSnap D U S p ∧ GridArray D A weights ∧ GridArray D U loads
  | .degrees p _ loads counts=>GridSnap D U S p ∧ GridArray D U loads ∧ GridArray D U counts
  | .stopped=>True

def GridPol (S : ℕ) : Option (Departure n)→Prop
  | none=>True
  | some p=>p.stages≤S ∧ WordArray S p.stamp

def GridFrame (D A U S : ℕ) (f : Frame n k cap b) :=
  ∀j : Fin k,GridSlot D A U S f.scratch[j.val] ∧ GridPol S f.policies[j.val]

theorem OnGrid.mono {q : ℚ} (x : OnGrid D U q) (h : U≤V) : OnGrid D V q := by
  obtain ⟨a,eq,sz⟩:=x;exact ⟨a,eq,sz.trans h⟩
theorem OnGrid.zero (D U : ℕ) : OnGrid D U 0 := ⟨0,by simp,by simp⟩
theorem OnGrid.one (D : ℕ) (d : 0<D) : OnGrid D D 1 :=
  ⟨(D:ℤ),by simp [d.ne'],by simp⟩
theorem OnGrid.add {x y : ℚ} (a : OnGrid D U x) (b : OnGrid D V y) : OnGrid D (U+V) (x+y) := by
  obtain ⟨z,rfl,h⟩:=a;obtain ⟨w,rfl,g⟩:=b
  exact ⟨z+w,by push_cast;ring,(Int.natAbs_add_le ..).trans (Nat.add_le_add h g)⟩

theorem OnGrid.check {q : ℚ} (a : OnGrid D U q) {w : ℕ} (d : 0<D) (wd : D<2^w) (wu : U<2^w) :
    ratOK w q=true := by
  obtain ⟨z,rfl,fit⟩:=a
  have c:=canonical_width (SignedFraction.mk z D d)
  exact decide_eq_true ⟨c.1.trans_lt (fit.trans_lt wu),c.2.trans_lt wd⟩

theorem GridArray.mono {x : Vector ℚ n} (g : GridArray D U x) (h : U≤V) : GridArray D V x :=
  fun j=>(g j).mono h
theorem GridArray.zero (D U : ℕ) : GridArray D U (Vector.replicate n 0) := by
  intro j;simp only [Vector.getElem_replicate];exact OnGrid.zero _ _
theorem GridSnap.mono {p : State n} (g : GridSnap D U S p) (h : U≤V) : GridSnap D V S p := ⟨g.1.mono h,g.2⟩
theorem GridSlot.mono {s : WorkSlot n cap} (g : GridSlot D A U S s) (h : U≤V) : GridSlot D A V S s := by
  cases s with
  | frozen p | reference p _ => exact GridSnap.mono g h
  | candidates _ _ _ _ => exact ⟨g.1.mono h,g.2.1,g.2.2.mono h⟩
  | degrees _ _ _ _ => exact ⟨g.1.mono h,g.2.1.mono h,g.2.2.mono h⟩
  | stopped=>trivial

theorem grid_update (T : Finset (Fin n)) (a : Fin n→ℚ) (g : Vector ℚ n) (e : Edge n)
    (unit : ∀v,OnGrid D A (a v)) (live : GridArray D U g) : GridArray D (U+A) (updateQ T a g e) := by
  intro v;unfold updateQ;split
  · by_cases right : v.val=e.hi.val
    · simpa [Vector.getElem_set,right] using (live e.hi).add (unit e.lo)
    · by_cases left : v.val=e.lo.val
      · have ne : e.hi.val≠e.lo.val := (Nat.ne_of_lt e.lt).symm
        simpa [Vector.getElem_set,left,ne] using (live e.lo).add (unit e.hi)
      · simpa [Vector.getElem_set,right,left,Ne.symm right,Ne.symm left] using (live v).mono (Nat.le_add_right ..)
  · exact (live v).mono (Nat.le_add_right ..)

theorem grid_arrival (s : WorkSlot n cap) (yes : Bool) (x : Record n)
    (g : GridSlot D A U S s) (d : 0<D) (da : D≤A) : GridSlot D A (U+A) S (onArrival s yes x) := by
  cases yes with
  | false=>exact g.mono (Nat.le_add_right ..)
  | true=>
    cases s with
    | reference p q=>exact GridSnap.mono g (Nat.le_add_right ..)
    | frozen p=>exact GridSnap.mono g (Nat.le_add_right ..)
    | stopped=>trivial
    | candidates p T w a=>exact ⟨g.1.mono (Nat.le_add_right ..),g.2.1,grid_update T _ _ _ g.2.1 g.2.2⟩
    | degrees p T a c=>exact ⟨g.1.mono (Nat.le_add_right ..),g.2.1.mono (Nat.le_add_right ..),
        grid_update T _ _ _ (fun _=>(OnGrid.one D d).mono da) g.2.2⟩

end MatchingPTAS.Resources
