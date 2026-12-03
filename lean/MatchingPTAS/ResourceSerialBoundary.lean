import MatchingPTAS.ResourceSerialSlotBoundary
import MatchingPTAS.ResourceSerialReplayBoundary

/-! Bit-register implementation of the physical operation at a quota boundary.
A root score is supplied by a separately metered common-grid circuit. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap v w t : ℕ} {τ : ℚ}

def storedBoundary (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B u q : ℕ)
    (short : a.K*cap<2^q) (capFit : cap<2^q) (one : Word w) (units : Record n→ℕ)
    (cmd : Window a.K) (s : StoredFrame n a.K cap a.B w)
    (score : Fin a.K→ℕ→List (Record n)→Fin n→WithGates (Bool×Word w)) (limit : Fin a.K→ℕ→Word w)
    (words : WordTape t) (off : ℕ) : WithGates (StoredFrame n a.K cap a.B w) :=
  let code:=a.code (cap:=cap) units
  let install:=fun (g : Fin a.K) (f : Fin a.K→StoredSlot n cap w→WithGates (StoredSlot n cap w))=>
    let r:=groupWrite code.group g s.slots f
    WithGates.mk {s with slots:=r.result} r.gates
  match cmd with
  | .mark g=>
    let rows:=entryReplay ids B s.boxes g none
    let hits:=fairPath (replayTree (code.originalRate g) rows.result) words off
    let killed:=markEndpoints ids hits
    ⟨{s with censors:=s.censors.set g.val killed.result},rows.gates+killed.gates⟩
  | .reference g i=>
    let f:=some s.censors[g.val]
    let rows:=entryReplay ids B s.boxes g f
    let hits:=fairPath (replayTree (code.referenceRate g i) rows.result) words off
    have fit : hits.length<2^q:=((replay_path_length (code.referenceRate g i) rows.result words off).trans (replay_capacity ids B s.boxes g f)).trans_lt short
    let buf:=install g (fun _ st=>installReplay q capFit hits fit st)
    ⟨buf.result,rows.gates+buf.gates⟩
  | .candidates g i=>install g (fun j st=>startScores (fromNat u i) st (score j i))
  | .degrees g _=>install g (fun _ st=>startDegrees ids one st)
  | .close g i=>install g (fun j st=>closeSaved ids one (limit j i) (fromNat u i) (fromNat u (i+1)) st)
  | .freeze g stages=>
    let r:=groupMap code g s.policies (fun j _=>installPolicy stages s.slots[j.val])
    let scratch:=groupWrite code.group g s.slots (fun _ _=>⟨.frozen (emptySnap n w),0⟩)
    ⟨{s with policies:=r,slots:=scratch.result},a.K*3⟩

def boundaryWork (n k cap v B u q w H : ℕ) :=
  replayBill n k cap v B+(k*cap)*(2*(n*(3*v)))+k*(6*q+3+n*(n*(3*v)+12*w+7*u+12+H))

def stampOk (s : StoredSlot n cap w) (u : ℕ) : Prop :=
  match s with
  | .reference p _ | .candidates p .. | .degrees p .. | .frozen p=>∀j : Fin n,p.stamp[j.val]<2^u
  | .stopped=>True

def stageId {k} : Window k → ℕ
  | .mark _=>0
  | .reference _ i | .candidates _ i | .degrees _ i | .close _ i | .freeze _ i=>i

set_option maxHeartbeats 750000 in
theorem full_boundary (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B u q H : ℕ)
    (short : a.K*cap<2^q) (capFit : cap<2^q) (one : Word w) (pos : 0<val one) (units : Record n→ℕ)
    (cmd : Window a.K) (s : StoredFrame n a.K cap a.B w)
    (bound : ∀j : Fin a.K,∀x∈s.boxes[j.val].rows,recordBound B x)
    (score : Fin a.K→ℕ→List (Record n)→Fin n→WithGates (Bool×Word w)) (limit : Fin a.K→ℕ→Word w)
    (words : WordTape t) (off : ℕ) (range : stageId cmd+1<2^u)
    (stamps : ∀j : Fin a.K,stampOk s.slots[j.val] u)
    (correct : ∀g i,cmd=.candidates g i→∀j : Fin a.K,(a.code (cap:=cap) units).group j=g→∀prior xs h,s.slots[j.val]=.reference prior (.live xs h)→∀v' : Fin n,loadValue (val one) (score j i xs v').result=
       (a.code units).score (s.denote (val one)).colors (s.denote (val one)).censors s.boxes j i xs v')
    (cost : ∀g i,cmd=.candidates g i→∀j : Fin a.K,(a.code (cap:=cap) units).group j=g→∀prior xs h,s.slots[j.val]=.reference prior (.live xs h)→∀v' : Fin n,(score j i xs v').gates≤H)
    (cut : ∀j i,((val (limit j i)):ℤ)=⌊(val one:ℚ)*((a.code (cap:=cap) units).degreeLimit j i)⌋) :
    let code:=a.code (cap:=cap) units
    let job:=storedBoundary a ids B u q short capFit one units cmd s score limit words off
    job.result.denote (val one)=fairPath (entryTree code cmd (s.denote (val one))) words off ∧
    job.gates≤boundaryWork n a.K cap v B u q w H := by
  intro code job
  let den:=StoredSlot.denote (n:=n) (cap:=cap) (w:=w) (val one)
  let U:=a.K
  let per:=6*q+3+n*(n*(3*v)+12*w+7*u+12+H)
  have slack : U*per≤boundaryWork n U cap v B u q w H :=by dsimp [boundaryWork,per];omega
  have group (g : Fin a.K) (f : Fin a.K→StoredSlot n cap w→WithGates (StoredSlot n cap w))
      (model : Fin a.K→WorkSlot n cap→WorkSlot n cap)
      (ok : ∀j : Fin a.K,den (f j s.slots[j.val]).result=model j (den s.slots[j.val]))
      (bill : ∀j : Fin a.K,(f j s.slots[j.val]).gates≤per) :=group_write code g s.slots f den model per ok bill
  cases cmd with
  | mark g=>
    have rows:=recipe_replay a ids B (val one) units s g none bound
    let xs:=(entryReplay ids B s.boxes g none).result
    let hits:= fairPath (replayTree (code.originalRate g) xs) words off
    obtain ⟨eq,paid⟩:=mark_endpoints ids hits
    have size:= (replay_path_length (code.originalRate g) xs words off).trans rows.2.1
    have fee:=Nat.add_le_add rows.2.2 (paid.trans (Nat.mul_le_mul_right _ size))
    constructor
    · unfold entryTree
      rw [path_lift,fair_path_map]
      simp only [job,storedBoundary,StoredFrame.denote,Vector.map_set]
      have orig : xs=visible code (s.denote (val one)) g:=rows.1
      have key : (markEndpoints ids hits).result.rows.toFinset=killedBy
          (fairPath (replayTree (code.originalRate g) (visible code (s.denote (val one)) g)) words off):=eq.trans (by rw [←orig])
      rw [key];rfl
    · exact fee.trans (Nat.le_add_right ..)
  | reference g i=>
    let f:=some s.censors[g.val]
    have rows:=recipe_replay a ids B (val one) units s g f bound
    let xs:=(entryReplay ids B s.boxes g f).result
    let hits:=fairPath (replayTree (code.referenceRate g i) xs) words off
    have fit: hits.length<2^q:=((replay_path_length (code.referenceRate g i) xs words off).trans rows.2.1).trans_lt short
    let take:=fun (_ : Fin a.K) (st : StoredSlot n cap w)=>installReplay q capFit hits fit st
    have grp:=group g take (fun _ old=>replaySlot old hits)
      (fun j=>(install_replay (val one) q capFit hits fit s.slots[j.val]).1)
      (fun j=>(install_replay (val one) q capFit hits fit s.slots[j.val]).2.trans (by dsimp [per];omega))
    have same : xs=(visible code (s.denote (val one)) g).filter (surviving (s.denote (val one)).censors[g.val]):=by simpa [f,StoredFrame.denote] using rows.1
    constructor
    · unfold entryTree
      rw [path_lift,fair_path_map]
      have sampled : hits=fairPath (replayTree (code.referenceRate g i)
          ((visible code (s.denote (val one)) g).filter (surviving (s.denote (val one)).censors[g.val]))) words off:=
        congrArg (fun z=>fairPath (replayTree (code.referenceRate g i) z) words off) same
      have fixed:=congrArg (fun h=>groupMap code g (s.slots.map den) (fun _ old=>replaySlot old h)) sampled
      exact congrArg (fun slots=>Frame.mk _ _ _ _ slots) (grp.1.trans fixed)
    · exact (Nat.add_le_add rows.2.2 grp.2).trans (by dsimp [boundaryWork,U,per];omega)
  | candidates g i=>
    have iv : val (fromNat u i)=i:=fromNat_val _ _ (by change i+1<_ at range;omega)
    let take:=fun (j : Fin a.K) (st : StoredSlot n cap w)=>startScores (fromNat u i) st (score j i)
    have data (j : Fin a.K) (hj : code.group j=g):=start_scores (val one) (fromNat u i) s.slots[j.val] (score j i) _ H (correct g i rfl j hj) (cost g i rfl j hj)
      (fun prior rows pf h=>by have ok:=stamps j;rw [h] at ok;exact ok)
    have grp:=active_group_write code g s.slots take den (fun j st=>openCandidates i (code.score (s.denote (val one)).colors (s.denote (val one)).censors s.boxes j i) st) per
      (fun j hj=>by simpa only [iv] using (data j hj).1) (fun j hj=>(data j hj).2.trans (by dsimp [per];apply (Nat.mul_le_mul_left n _).trans (Nat.le_add_left ..);omega))
    exact ⟨by simp only [job,storedBoundary,entryTree,fairPath,StoredFrame.denote];rw [grp.1] <;> rfl,grp.2.trans slack⟩
  | degrees g i=>
    have grp:=group g (fun _ st=>startDegrees ids one st) (fun _=>openDegrees)
      (fun j=>(start_degrees ids one pos s.slots[j.val]).1)
      (fun j=>(start_degrees ids one pos s.slots[j.val]).2.trans (by dsimp [per];apply (Nat.mul_le_mul_left n _).trans (Nat.le_add_left ..);omega))
    exact ⟨by simp only [job,storedBoundary,entryTree,fairPath,StoredFrame.denote];rw [grp.1] <;> rfl,grp.2.trans slack⟩
  | close g i=>
    change i+1<_ at range
    have iv:=fromNat_val u i (by omega)
    have nx:=fromNat_val u (i+1) range
    let take:=fun (j : Fin a.K) (st : StoredSlot n cap w)=>closeSaved ids one (limit j i) (fromNat u i) (fromNat u (i+1)) st
    have data (j : Fin a.K):=close_saved ids one (limit j i) (fromNat u i) (fromNat u (i+1)) pos (by rw [iv,nx]) _ (cut j i) s.slots[j.val]
      (fun prior T load count h=>by have ok:=stamps j;rw [h] at ok;exact ok)
    have grp:=group g take (fun j=>completeStage i (code.degreeLimit j i)) (fun j=>by simpa only [iv] using (data j).1)
      (fun j=>(data j).2.trans (by dsimp [per];apply (Nat.mul_le_mul_left n _).trans (Nat.le_add_left ..);omega))
    exact ⟨by simp only [job,storedBoundary,entryTree,fairPath,StoredFrame.denote];rw [grp.1] <;> rfl,grp.2.trans slack⟩
  | freeze g i=>
    have eq:=group_write code g s.slots (fun _ _=>(⟨.frozen (emptySnap n w),0⟩:WithGates (StoredSlot n cap w))) den
      (fun _ _=>WorkSlot.frozen ⟨Vector.replicate n 0,Vector.replicate n 0,Vector.replicate n false⟩) 0
      (fun _=>congrArg WorkSlot.frozen (empty_snap (n:=n) (w:=w) (val one))) (fun _=>le_rfl)
    constructor
    · simp only [job,storedBoundary,entryTree,fairPath,StoredFrame.denote];rw [eq.1]
      congr 1
      apply Vector.ext;intro l hl;simp only [groupMap,Vector.getElem_ofFn,Vector.getElem_map,install_policy (val one)];rfl
    · exact (Nat.mul_le_mul_left a.K (by dsimp [per];omega : 3≤per)).trans slack

end MatchingPTAS.Resources.Serial
