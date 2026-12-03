import MatchingPTAS.ResourceCompiledLaw
import MatchingPTAS.ResourceBitCost
import MatchingPTAS.ResourceWindowRun

/-! # Exact binomial quotas from bounded-depth binary decisions -/
namespace MatchingPTAS.Resources

def drawTally (p : ℚ) (N : ℕ) : (r j : ℕ)→j+r≤N→CoinPlan (Fin (N+1)) r
  | 0,j,h=>.done ⟨j,by omega⟩
  | r+1,j,h=>ratNode p (fun b=>if b then drawTally p N r (j+1) (by omega) else drawTally p N r j (by omega))

theorem drawTally_atom (p : ℚ) (N r j : ℕ) (bound : j+r≤N) (v : Fin (N+1)) :
    (((drawTally p N r j bound).law) v).toReal =
      binomialMean (clippedChance p:ℝ) r j (fun i=>if i=v.val then 1 else 0) := by
  induction r generalizing j with
  | zero=>
    by_cases eq : j=v.val
    · have e : (⟨j,by omega⟩ : Fin (N+1))=v := Fin.ext eq
      simp [drawTally,CoinPlan.law,binomialMean,PMF.pure_apply,eq,e]
    · have e : v≠(⟨j,by omega⟩ : Fin (N+1)) := fun t=>eq (congrArg Fin.val t).symm
      simp [drawTally,CoinPlan.law,binomialMean,PMF.pure_apply,eq,e]
  | succ r ih=>rw [drawTally,ratNode_law,mixed_choice];simp only [Bool.false_eq_true,if_false,if_true,ih,binomialMean]

theorem drawTally_law (p : ℚ) (N : ℕ) :
    (drawTally p N N 0 (by simp)).law=quotaDraw p N := by
  apply PMF.ext;intro v
  apply (ENNReal.toReal_eq_toReal_iff' ((drawTally p N N 0 (by simp)).law.apply_ne_top v) ((quotaDraw p N).apply_ne_top v)).mp
  rw [drawTally_atom]
  have bounds : 0≤clippedChance p ∧ clippedChance p≤1 := requestFraction_unit (.random p)
  have same : clippedChance (clippedChance p)=clippedChance p := by
    change min 1 (max 0 (clippedChance p))=clippedChance p;rw [max_eq_right bounds.1,min_eq_right bounds.2]
  have qeq : quotaDraw (clippedChance p) N=quotaDraw p N := by simp only [quotaDraw,same]
  rw [←qeq,quota_draw_atom _ bounds.1 bounds.2]

variable {J : Type}

/-- The rate of the random request depends only on its public program row.
The remaining quota argument decreases by the actual returned tally. -/
def planTree (N : ℕ) : (s : List (J×Request))→(k : ℕ)→k≤N→CoinPlan (List (J×ℕ)) (s.length*N)
  | [],_,_=>.done []
  | (j,req)::rs,k,h=>
    let tail := fun (q : Fin (k+1))=>
      let children:=planTree N rs (k-q.val) (by omega)
      children.thenPlan (fun as=> (CoinPlan.done ((j,q.val)::as) : CoinPlan _ 0))
    match req with
    | .boundary=>(tail 0).liftTo (by simp [Nat.succ_mul])
    | .random p=>((drawTally p k k 0 (by simp)).thenPlan tail).liftTo (by simp [Nat.succ_mul];omega)

theorem planTree_law (N : ℕ) (ss : List (J×Request)) (k : ℕ) (h : k≤N) :
    (planTree N ss k h).law=drawPlan k ss := by
  induction ss generalizing k with
  | nil=>rfl
  | cons a ss ih=>
    obtain ⟨j,_|p⟩ := a
    · simp only [planTree,CoinPlan.law_lift,CoinPlan.law_then,CoinPlan.law,drawPlan,
        ih,Fin.val_zero,Nat.sub_zero]
      rfl
    · simp only [planTree,CoinPlan.law_lift,CoinPlan.law_then,drawTally_law,ih,drawPlan,CoinPlan.law]
      rfl

end MatchingPTAS.Resources
