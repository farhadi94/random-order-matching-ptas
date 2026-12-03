import MatchingPTAS.ResourceFairSerial
import MatchingPTAS.ResourceSerialVoteScan

/-! The register-level vote scan is the actual path of the controller's
adaptive fair-word tree on one physical record. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {A X : Type} {N V t : ℕ}

private theorem path_bump (x : CoinPlan A N) (words : WordTape t) (i : ℕ) :
    fairPath x.bump words i=fairPath x words i := by
  induction x generalizing i with
  | done=>rfl
  | request a d ha hd nx ih=>simp only [CoinPlan.bump,fairPath,ih]

private theorem path_pad (x : CoinPlan A N) (l : ℕ) (words : WordTape t) (i : ℕ) :
    fairPath (x.pad l) words i=fairPath x words i := by
  induction l with
  | zero=>rfl
  | succ l ih=>simp [CoinPlan.pad,path_bump,ih]

theorem path_lift (x : CoinPlan A N) (h : N≤V) (words : WordTape t) (i : ℕ) :
    fairPath (x.liftTo h) words i=fairPath x words i := by
  have castEq {r l : ℕ} (e : r=l) (X : CoinPlan A r) : fairPath (e ▸ X) words i=fairPath X words i:=by cases e;rfl
  simp only [CoinPlan.liftTo,castEq,path_pad]

theorem driven_step_tree (prob : X→A→ℚ) (writeBit : X→A→Bool→A) (xs : List X) (s : A)
    (words : WordTape t) (offset : ℕ) :
    fairPath (stepTree prob writeBit xs s) words offset =
      (xs.zipIdx offset).foldl (fun st z=>
        let p:=clippedChance (prob z.1 st)
        writeBit z.1 st (CoinPlan.fairAnswer p.num.toNat p.den t (words z.2 (wordBits p.den)))) s := by
  induction xs generalizing s offset with
  | nil=>rfl
  | cons x xs ih=>simp only [stepTree,ratNode,fairPath,List.zipIdx_cons,List.foldl_cons,ih]

def votePathBits {k : ℕ} (words : WordTape t) (offset : ℕ) (j : Fin k) (a d : ℕ) : Bool :=
  CoinPlan.fairAnswer a d t (words (offset+j.val) (wordBits d))

theorem driven_votes {n k cap b} (c : CopyCode n k cap b) (s : Frame n k cap b) (x : Record n)
    (words : WordTape t) (offset : ℕ) :
    fairPath (voteTree c s x) words offset=
      (List.finRange k).foldl (conditionedVote (c.candidate s.colors) c.prefixRates s.policies x (votePathBits words offset))
        (Vector.replicate k false) := by
  have indices : (List.finRange k).zipIdx offset=(List.finRange k).map (fun j=>(j,offset+j.val)):=by
    apply List.ext_getElem <;> simp
  simp only [voteTree,path_lift,driven_step_tree,indices,List.foldl_map]
  rfl

variable {O I W n v : ℕ} {τ : ℚ}

theorem run_votes {cap B C u o : ℕ} (a : ProgramRecipe O I W τ) (ids : n≤2^v) (unit : Record n→ℕ)
    (s : Frame n a.K cap a.B) (row : Fin a.K→Vertices n) (x : Record n)
    (words : WordTape t) (offset : ℕ) (fit : recordBound B x)
    (cut : ∀j,(row j).rows.toFinset=s.colors[(a.cut (coords j).1).val])
    (thresholds : ∀j,(a.toll j).num.natAbs<2^C ∧ (a.toll j).den<2^C)
    (frozen : ∀j : Fin a.K,∀f,s.policies[j.val]=some f → f.stages<2^u ∧ (∀i : Fin n,f.stamp[i.val]<2^u) ∧
      let p:=clippedChance (suffixChance ((a.code (cap:=cap) unit).prefixRates j) f x.edge)
      p.num.toNat<2^o ∧ p.den<2^o) :
    let code:=a.code (cap:=cap) unit
    let f:=votedCell a ids B C u o row code.prefixRates s.policies x (votePathBits words offset)
    let job:=gateStep f (List.finRange a.K) (Vector.replicate a.K false) 0
    job.result=fairPath (voteTree code s x) words offset ∧
    job.gates≤a.K*(a.K+2*(n*(3*v))+(10*C+6)*(B+C)+4+(2*(n*(3*v))+2*(2^((u+u)+u)*(4*o)))) := by
  intro code f job
  let K:=a.K+2*(n*(3*v))+(10*C+6)*(B+C)+4+(2*(n*(3*v))+2*(2^((u+u)+u)*(4*o)))
  have cell (j : Fin a.K) (m : Vector Bool a.K) :=
    voted_cell (cap:=cap) a ids unit s.colors row x s.policies (votePathBits words offset) j m fit (cut j)
      (thresholds j).1 (thresholds j).2 (frozen j)
  obtain ⟨sem,pay⟩:=gate_step f (List.finRange a.K) (Vector.replicate a.K false) 0 K (fun j _ m=>(cell j m).2)
  have same (m : Vector Bool a.K) (j : Fin a.K) : (f j m).result=
      conditionedVote (code.candidate s.colors) code.prefixRates s.policies x (votePathBits words offset) m j :=
    (cell j m).1
  refine ⟨sem.trans ?_,by simpa [job,K] using pay⟩
  rw [driven_votes]
  simp only [same]

end MatchingPTAS.Resources.Serial
