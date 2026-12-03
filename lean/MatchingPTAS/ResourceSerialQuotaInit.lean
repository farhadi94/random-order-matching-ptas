import MatchingPTAS.ResourceFairOperationCursor
import MatchingPTAS.ResourceSerialClock
import MatchingPTAS.ResourceCompiledQuotas

/-! Labeled quota generation for a possibly incorrect horizon. Running
counts and the remaining number of available records are binary words. -/
namespace MatchingPTAS.Resources.Serial
variable {X Y J : Type} {L R t : ℕ}

theorem path_then (x : CoinPlan X L) (f : X→CoinPlan Y R) (bits : WordTape t) (i : ℕ) :
    fairPath (x.thenPlan f) bits i=fairPath (f (fairPath x bits i)) bits (fairNext x bits i) ∧
    fairNext (x.thenPlan f) bits i=fairNext (f (fairPath x bits i)) bits (fairNext x bits i) := by
  have eq:=trail_then x f (repaired bits) i
  simp only [repair_path,Trail.after] at eq
  exact ⟨Option.some.inj (congrArg Trail.out eq),congrArg Trail.next eq⟩

def binaryTally (q : ℕ) (p : ℚ) (bits : WordTape t) : ℕ→ℕ→ℕ→WithGates ℕ
  | 0,z,_=>⟨z,0⟩
  | r+1,z,i=>
    let chance:=clippedChance p
    let b:=CoinPlan.fairAnswer chance.num.toNat chance.den t (bits i (wordBits chance.den))
    let up:=plus (fromNat q z) (zero q) b
    let rest:=binaryTally q p bits r (val up.result.1) (i+1)
    ⟨rest.result,up.gates+rest.gates⟩

theorem binary_tally (q N r z : ℕ) (h : z+r≤N) (fits : N<2^q) (p : ℚ) (bits : WordTape t) (i : ℕ) :
    let machine:=binaryTally q p bits r z i
    let tree:=drawTally p N r z h
    machine.result=(fairPath tree bits i).val ∧ fairNext tree bits i=i+r ∧ machine.gates=r*(5*q):=by
  induction r generalizing z i with
  | zero=>simp [binaryTally,drawTally,fairPath,fairNext]
  | succ r ih=>
    let prob:=clippedChance p
    let vote:=CoinPlan.fairAnswer prob.num.toNat prob.den t (bits i (wordBits prob.den))
    have bb : bit vote≤1:=by cases vote <;> decide
    have inc:=quota_tally q z vote (by omega)
    dsimp only [binaryTally,drawTally,ratNode,fairPath,fairNext]
    generalize ev: CoinPlan.fairAnswer (clippedChance p).num.toNat (clippedChance p).den t (bits i (wordBits (clippedChance p).den))=b
    have same : vote=b:=ev
    rw [same] at inc
    rw [inc.1,inc.2]
    cases e:b with
    | false=>
      have after:=ih z (by omega) (i+1)
      simp only [bit,Bool.false_eq_true,if_false,Nat.add_zero] at *
      exact ⟨after.1,by rw [after.2.1];omega,by rw [after.2.2];ring⟩
    | true=>
      have after:=ih (z+1) (by omega) (i+1)
      simp only [bit,if_true] at *
      exact ⟨after.1,by rw [after.2.1];omega,by rw [after.2.2];ring⟩

def registerPlan (q : ℕ) (bits : WordTape t) : List (J×Request)→ℕ→ℕ→WithGates (List (J×ℕ)×ℕ)
  | [],_,i=>⟨([],i),0⟩
  | (j,.boundary)::ss,k,i=>
    let next:=registerPlan q bits ss k i
    ⟨((j,0)::next.result.1,next.result.2),next.gates⟩
  | (j,.random p)::ss,k,i=>
    let picked:=binaryTally q p bits k 0 i
    let rem:=difference (fromNat q k) (fromNat q picked.result)
    let late:=registerPlan q bits ss (val rem.result.1) (i+k)
    ⟨((j,picked.result)::late.result.1,late.result.2),picked.gates+rem.gates+late.gates⟩

theorem installed_quotas (N q : ℕ) (fit : N<2^q) (bits : WordTape t) (ss : List (J×Request)) (k i : ℕ) (h : k≤N) :
    let costed:=registerPlan q bits ss k i
    let tree:=planTree N ss k h
    costed.result=(fairPath tree bits i,fairNext tree bits i) ∧ costed.gates≤ss.length*(N*(5*q)+6*q) :=by
  induction ss generalizing k i with
  | nil=>simp [registerPlan,planTree,fairPath,fairNext]
  | cons pair ss ih=>
    rcases pair with ⟨j,_|p⟩
    · let rest:=planTree N ss k h
      have tail:=ih k i h
      simp only [registerPlan,planTree,path_lift,next_lift,(path_then ..).1,(path_then ..).2,fairPath,fairNext,
        Fin.val_zero,Nat.sub_zero,List.length_cons]
      exact ⟨by rw [tail.1],tail.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    · let draws:=drawTally p k k 0 (by simp)
      let a:=fairPath draws bits i
      have tally:=binary_tally q k k 0 (by simp) (h.trans_lt fit) p bits i
      have outgoing : a.val≤k:=Nat.le_of_lt_succ a.isLt
      have cmp:=difference_spec (fromNat q k) (fromNat q a.val)
      rw [fromNat_val _ _ (h.trans_lt fit),fromNat_val _ _ (outgoing.trans_lt (h.trans_lt fit))] at cmp
      have remain:=cmp.2.1 (cmp.1.mpr outgoing)
      have tail:=ih (k-a.val) (i+k) ((Nat.sub_le ..).trans h)
      simp only [registerPlan,planTree,path_lift,next_lift,(path_then ..).1,(path_then ..).2,fairPath,fairNext,
        List.length_cons]
      have picked : (binaryTally q p bits k 0 i).result=a.val:=tally.1
      rw [picked,remain,tally.2.2,cmp.2.2]
      have advance : fairNext draws bits i=i+k:=tally.2.1
      change (_ = ((j,a.val)::_ ,_) ∧ _)
      refine ⟨?_,?_⟩
      · rw [tail.1];simp only [show fairNext (drawTally p k k 0 (by simp)) bits i=i+k from advance];rfl
      · have mono:=Nat.mul_le_mul_right (5*q) h
        calc
          _ ≤ (N*(5*q)+6*q)+ss.length*(N*(5*q)+6*q):=Nat.add_le_add (Nat.add_le_add_right mono _) tail.2
          _ = _ := by ring

end MatchingPTAS.Resources.Serial
