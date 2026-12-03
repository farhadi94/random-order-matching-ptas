import MatchingPTAS.TrainingSchedule

/-! Choose enough geometric scales from the number of vertices alone.
The largest scale dominates every simple-graph degree, the smallest scale
is fixed, and the number of stages is logarithmic in the number of vertices. -/
namespace MatchingPTAS.Concentration
open Finset

def horizonDegree (M S : ℕ) (B ρ : ℚ) (i : ℕ) : ℚ := (B*ρ^(S-1-i))^M

theorem finite_horizon (M : ℕ) (hM : 0<M) {B ρ : ℚ} (hB : 1≤B) (hρ : 1<ρ) :
    ∃ k : ℕ, 0<k ∧ ∀ n : ℕ, let S := k*(1+Nat.log 2 n)+1
      (n:ℚ) ≤ horizonDegree M S B ρ 0 ∧ horizonDegree M S B ρ (S-1)=B^M ∧
      (∀ i, i+1<S → horizonDegree M S B ρ i=ρ^M*horizonDegree M S B ρ (i+1)) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2:ℚ) hρ
  have kp : 0<k := by cases k with
    | zero => norm_num at hk
    | succ => omega
  refine ⟨k,kp,fun n => ?_⟩
  intro S
  have ncap : (n:ℚ) ≤ (2:ℚ)^(1+Nat.log 2 n) := by
    exact_mod_cast (by simpa [Nat.add_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le : n≤2^(1+Nat.log 2 n))
  have major : (n:ℚ)≤ρ^(S-1) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) hk.le (1+Nat.log 2 n)
    simpa [S,pow_mul] using ncap.trans h
  constructor
  · change (n:ℚ)≤(B*ρ^(S-1))^M
    have bp : 1≤B*ρ^(S-1) := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hρ.le)
    have mid : (n:ℚ) ≤ B*ρ^(S-1) := major.trans (le_mul_of_one_le_left (by positivity) hB)
    exact mid.trans (by simpa only [pow_one] using pow_le_pow_right₀ bp hM)
  constructor
  · simp [horizonDegree]
  · intro i hi
    unfold horizonDegree
    rw [show (S-1-i) = (S-1-(i+1))+1 by omega,pow_succ,← mul_pow]
    congr 1
    ring

end MatchingPTAS.Concentration
