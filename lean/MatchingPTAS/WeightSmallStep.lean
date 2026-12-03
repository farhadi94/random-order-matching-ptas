import MatchingPTAS.WeightSmallRun
import MatchingPTAS.WeightRouterChildResources

/-! The small-horizon fallback has a dummy child with no storage. The
physical counter and record buffer therefore determine its entire state.
The measured transition charges both buffer scans and the new row write. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources Resources.Serial WeightSparseBank

def shortState (n cap L W count : ℕ) (xs : List (Record n)) : (bufferedBranch n cap L W).core.State :=
  ⟨count,xs,fun _ i=>Fin.elim0 i⟩

theorem short_state_ext {n cap L W : ℕ} {s t : (bufferedBranch n cap L W).core.State}
    (time : s.count=t.count) (data : s.buf=t.buf) : s=t := by
  cases s with | mk a x f=>
    cases t with | mk b y g=>
      dsimp at time data
      cases time
      cases data
      have same : f=g:=funext fun _=>funext fun i : Fin 0=>Fin.elim0 i
      cases same
      rfl

private theorem determined {α : Type} (p : PMF α) (x : α) (eq : ∀y∈p.support,y=x) : p=PMF.pure x := by
  calc
    p = p.bind PMF.pure := (PMF.bind_pure p).symm
    _ = p.bind (fun _=>PMF.pure x) := on_support_public _ _ _ (fun y h=>congrArg PMF.pure (eq y h))
    _ = PMF.pure x := PMF.bind_const ..

theorem short_start (n cap L W : ℕ) : (bufferedBranch n cap L W).core.start=PMF.pure (shortState n cap L W 0 []) := by
  apply determined
  intro s hs
  obtain ⟨z,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hs
  exact short_state_ext rfl rfl

theorem short_step {n cap L W : ℕ} (s : (bufferedBranch n cap L W).core.State) (x : Record n) :
    (bufferedBranch n cap L W).core.step s x=PMF.pure (shortState n cap L W (s.count+1) (bufferNext cap s.count s.buf x)) := by
  apply determined
  intro y hy
  obtain ⟨z,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hy
  exact short_state_ext rfl rfl

def shortResident {n cap L W : ℕ} (w R : ℕ) (s : (bufferedBranch n cap L W).core.State) := w+s.buf.length*R

def shortOpen (n cap L W w : ℕ) : PMF (MeteredChild (bufferedBranch n cap L W).core.State) :=
  PMF.pure ⟨shortState n cap L W 0 [],w,w,w⟩

def shortAdvance {n w cap L W : ℕ} (limit : Word w) (R : ℕ) (s : (bufferedBranch n cap L W).core.State) (x : Record n) :=
  let before : BufferRegisters n w:=⟨fromNat w s.count,s.buf.reverse⟩
  let q:=receive limit R ⟨before,0⟩ x
  let z:=shortState n cap L W (val q.result.count) q.result.rows.reverse
  let scans:=(s.buf.length+q.result.rows.length)*R
  PMF.pure (⟨z,shortResident w R z,w+scans+q.gates,6*w+3+(2*(s.buf.length+q.result.rows.length)+1)*R⟩ : MeteredChild _)

theorem short_advance {n w cap L W : ℕ} (limit : Word w) (R : ℕ) (right : val limit=cap)
    (s : (bufferedBranch n cap L W).core.State) (x : Record n) (room : s.count+1<2^w) (fit : s.buf.length≤cap) :
    let p:=shortAdvance limit R s x
    p.map MeteredChild.value=(bufferedBranch n cap L W).core.step s x ∧
      childLimit p (w+(cap+1)*R) (12*w+1+(2*cap+2)*R) (6*w+3+(4*cap+3)*R) := by
  intro p
  let before : BufferRegisters n w:=⟨fromNat w s.count,s.buf.reverse⟩
  let q:=receive limit R ⟨before,0⟩ x
  have atTime : val before.count=s.count:=fromNat_val _ _ (by omega)
  have inc:=count_next before.count (by rw [atTime];exact room)
  have test : (below before.count limit).result=decide (s.count<cap):=by rw [(below_spec ..).1,atTime,right]
  have newTime : val q.result.count=s.count+1:=inc.1.trans (congrArg (fun i=>i+1) atTime)
  have newBuf : q.result.rows.reverse=bufferNext cap s.count s.buf x:=by
    change (if (below before.count limit).result then x::s.buf.reverse else s.buf.reverse).reverse=_
    rw [test]
    by_cases keep:s.count<cap <;> simp [keep,bufferNext]
  have length : q.result.rows.length≤cap+1:=by
    rw [←List.length_reverse,newBuf];unfold bufferNext;split <;> simp_all <;> omega
  have bill : q.gates≤11*w+1+R:=by
    change 0+(below before.count limit).gates+(countNext before.count).gates+(if _ then R else 0)≤_
    rw [(below_spec ..).2,inc.2]
    split <;> omega
  constructor
  · rw [short_step]
    change (PMF.pure _).map MeteredChild.value=_
    rw [PMF.pure_map]
    exact congrArg PMF.pure (short_state_ext newTime newBuf)
  · intro a ha
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp ha
    have small:=Nat.mul_le_mul_right R length
    have copied:=Nat.mul_le_mul_right R (Nat.add_le_add fit length)
    have peak:=Nat.mul_le_mul_right R (show 2*(s.buf.length+q.result.rows.length)+1≤4*cap+3 by omega)
    change w+q.result.rows.reverse.length*R≤_ ∧ w+(s.buf.length+q.result.rows.length)*R+q.gates≤_ ∧
      6*w+3+(2*(s.buf.length+q.result.rows.length)+1)*R≤_
    simp only [List.length_reverse]
    refine ⟨Nat.add_le_add_left small _,?_,Nat.add_le_add_left peak _⟩
    rw [show (2*cap+2)*R=(cap+(cap+1))*R+R by ring]
    omega

end MatchingPTAS.WeightBlocks
