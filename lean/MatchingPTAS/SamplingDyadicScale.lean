import MatchingPTAS.SamplingScaleChoice
import Mathlib.Data.Nat.Log

/-! Choose an implementable dyadic rate with the required slow growth as a
function of the candidate degree. Its reciprocal is within a factor of two
of the indicated integer-degree root, uniformly over all graph sizes. -/
namespace MatchingPTAS.Concentration

def dyadicCutoff (M N : ℕ) := 2^Nat.log (2^M) N

theorem dyadic_bracket {M N : ℕ} (hM : 0<M) (hN : 0<N) :
    (dyadicCutoff M N)^M ≤ N ∧ N < (2*dyadicCutoff M N)^M := by
  let j := Nat.log (2^M) N
  have hb : 1 < (2:ℕ)^M := Nat.one_lt_pow (Nat.ne_of_gt hM) (by decide)
  have swap (j : ℕ) : (2^j)^M = ((2:ℕ)^M)^j := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  change (2^j)^M ≤ N ∧ N < (2*2^j)^M
  constructor
  · rw [swap]; exact Nat.pow_log_le_self _ (Nat.ne_of_gt hN)
  · rw [show 2*2^j = (2:ℕ)^(j+1) by rw [pow_succ,Nat.mul_comm],swap]
    exact Nat.lt_pow_succ_log_self hb _

theorem dyadic_cutoff_large {M N T : ℕ} (hM : 0<M) (hN : (2^M)^T ≤ N) :
    T ≤ dyadicCutoff M N := by
  have hb : 1 < (2:ℕ)^M := Nat.one_lt_pow (Nat.ne_of_gt hM) (by decide)
  have index := Nat.le_log_of_pow_le hb hN
  have powBound (k : ℕ) : k ≤ (2:ℕ)^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; have := Nat.pow_pos (show 0<2 by decide) (n:=k); omega
  exact index.trans (powBound _)

end MatchingPTAS.Concentration
