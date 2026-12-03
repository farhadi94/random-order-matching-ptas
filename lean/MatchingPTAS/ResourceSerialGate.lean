import MatchingPTAS.ResourceGuardLaw
import MatchingPTAS.ResourceSerialMatching
import MatchingPTAS.ResourceSerialCoins

/-! On a certified grid frame the numerical guard equals a structural
test, requiring two comparisons of the three-bit work-slot tag. -/
namespace MatchingPTAS.Resources.Serial
variable {n k cap b : ℕ}

def guardCell (s : WorkSlot n cap) (box : Box (Record n) cap) : WithGates Bool :=
  let tag:=fromNat 3 (fields s).kind.val
  let reference:=equal tag (fromNat 3 0)
  let stopped:=equal tag (fromNat 3 4)
  let referenceFull:=gAnd reference.result (isStopped (fields s).buf)
  let failed:=gOr stopped.result referenceFull.result
  let either:=gOr failed.result (isStopped box)
  let ok:=gNot either.result
  ⟨ok.result,reference.gates+stopped.gates+referenceFull.gates+failed.gates+either.gates+ok.gates⟩

theorem guard_cell (s : WorkSlot n cap) (box : Box (Record n) cap) :
    (guardCell s box).result=(scratchAlive s && !isStopped box) ∧ (guardCell s box).gates=22 := by
  let key:=fromNat 3 (fields s).kind.val
  have keyval : val key=(fields s).kind.val:=fromNat_val 3 _ (fields s).kind.isLt
  have same (i : ℕ) (hi : i<8) : (equal key (fromNat 3 i)).result=decide ((fields s).kind.val=i) := by
    apply Bool.eq_iff_iff.mpr
    rw [(equal_spec ..).1,keyval,fromNat_val 3 i hi,decide_eq_true_eq]
  have k₀:=same 0 (by decide)
  have k₄:=same 4 (by decide)
  have c₀:=(equal_spec key (fromNat 3 0)).2
  have c₄:=(equal_spec key (fromNat 3 4)).2
  dsimp [key] at k₀ k₄ c₀ c₄
  simp only [guardCell,gAnd,gOr,gNot,k₀,k₄,c₀,c₄]
  constructor
  · cases s with
    | reference st buf=>cases buf <;> cases box <;> rfl
    | candidates st m x y=>cases box <;> rfl
    | degrees st m x y=>cases box <;> rfl
    | frozen st=>cases box <;> rfl
    | stopped=>cases box <;> rfl
  · trivial

def guardScan (f : Frame n k cap b) : WithGates Bool :=
  checkAll (fun j : Fin k=>guardCell f.scratch[j.val] f.boxes[j.val]) (List.finRange k) 0

theorem guard_scan (f : Frame n k cap b) :
    (guardScan f).result=shapeGuard f ∧ (guardScan f).gates≤22*k := by
  obtain ⟨sem,pay⟩:=check_all (fun j : Fin k=>guardCell f.scratch[j.val] f.boxes[j.val])
    (List.finRange k) 0 22 (fun j _=>(guard_cell _ _).2.le)
  constructor
  · rw [guardScan,sem];apply Bool.eq_iff_iff.mpr
    simp [shapeGuard,List.all_eq_true,(guard_cell _ _).1]
  · simpa [guardScan,Nat.mul_comm] using pay

theorem numeric_guard_scan {D A U S w : ℕ} (f : Frame n k cap b)
    (grid : GridFrame D A U S f) (pd : 0<D) (d : D<2^w) (a : A<2^w) (u : U<2^w) (s : S<2^w) :
    (guardScan f).result=frameGuard w f ∧ (guardScan f).gates≤22*k :=
  ⟨(guard_scan f).1.trans (guard_same f grid pd d a u s).symm,(guard_scan f).2⟩

end MatchingPTAS.Resources.Serial
