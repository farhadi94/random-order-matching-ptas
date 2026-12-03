import MatchingPTAS.ResourceSerialReachedWrite
import MatchingPTAS.ResourceFairPaidPath
import MatchingPTAS.ResourceSerialTrailSource

/-! Every scored, replayed or arriving original row passes precisely the
same guard as the real bounded controller. No intermediate numerical guard
or failed trial discards an unbilled operation. -/
namespace MatchingPTAS.Resources.Serial
variable {n k cap b w t : ℕ}

def rawPlan (code : CopyCode n k cap b) (op : Operation n k) (f : Frame n k cap b) :
    CoinPlan (Frame n k cap b) (k*cap+k) :=
  match op with
  | .arrival win x=>((voteTree code f x).mapPlan (fun mask=>applyPhysical code win f mask x)).liftTo (by omega)
  | .boundary z=>(entryTree code z f).liftTo (by omega)

theorem raw_fair_supported (code : CopyCode n k cap b) (op : Operation n k) (f : Frame n k cap b)
    (bits : WordTape t) (i : ℕ) : fairPath (rawPlan code op f) bits i∈(rawFrameOp code op f).support := by
  have ok:=trail_supported (rawPlan code op f) (repaired bits) i _ (congrArg Trail.out (repair_path _ bits i))
  cases op with
  | arrival win x=>simpa [rawPlan,CoinPlan.law_lift,CoinPlan.law_mapPlan,voteTree_law,rawFrameOp,offerWindow] using ok
  | boundary z=>simpa [rawPlan,CoinPlan.law_lift,entryTree_law,rawFrameOp] using ok

def acceptStored (D : ℕ) (step : WithGates (StoredFrame n k cap b w)) : WithGates (Option (StoredFrame n k cap b w)) :=
  let g:=guardScan (step.result.denote D)
  ⟨if g.result then some step.result else none,step.gates+g.gates⟩

theorem actual_guarded_write (code : CopyCode n k cap b) (op : Operation n k) (s : StoredFrame n k cap b w)
    (bits : WordTape t) (i : ℕ) (step : WithGates (StoredFrame n k cap b w)) (D A U S G : ℕ)
    (pd : 0<D) (da : D≤A) (grid : GridFrame D A U S (s.denote D))
    (safe : safeOp code D A S op) (within : D<2^G ∧ A<2^G ∧ U+clockCost op*A<2^G ∧ S<2^G)
    (value : step.result.denote D=fairPath (rawPlan code op (s.denote D)) bits i) :
    (acceptStored D step).result.map (StoredFrame.denote D)=fairPath (frameAction code (frameGuard G) op (some (s.denote D))) bits i ∧
    (acceptStored D step).gates≤step.gates+22*k := by
  have raw:=raw_fair_supported code op (s.denote D) bits i
  rw [←value] at raw
  have after:=grid_step code op _ grid safe pd da _ raw
  obtain ⟨ok,cost⟩:=numeric_guard_scan _ after pd within.1 within.2.1 within.2.2.1 within.2.2.2
  refine ⟨?_,Nat.add_le_add_left cost _⟩
  have physical : fairPath (frameAction code (frameGuard G) op (some (s.denote D))) bits i=
        (if frameGuard G (step.result.denote D) then some (step.result.denote D) else none) :=by
    rw [value]
    cases op <;> simp only [frameAction,path_lift,fair_path_map,rawPlan]
  rw [physical]
  change (if (guardScan _).result then some step.result else none).map _=_
  rw [ok]
  split <;> rfl

end MatchingPTAS.Resources.Serial
