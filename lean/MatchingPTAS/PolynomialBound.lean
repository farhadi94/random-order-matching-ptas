import MatchingPTAS.PatternEnvelope

/-! Elementary polynomial envelopes for the number and absolute weight of
rooted patterns. Degrees and constants can depend on the local rule. -/
namespace MatchingPTAS.LocalPatterns

def PolynomialBound (f : ℕ → ℝ) :=
  ∃ (c : ℝ) (s : ℕ), 0 ≤ c ∧ ∀ k, |f k| ≤ c*(1+k)^s

namespace PolynomialBound

theorem const (c : ℝ) : PolynomialBound (fun _ => c) :=
  ⟨|c|,0,abs_nonneg _,by simp⟩

theorem argument : PolynomialBound (fun k => (k:ℝ)) := by
  refine ⟨1,1,zero_le_one,fun k => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg k),pow_one,one_mul]
  linarith

theorem add {f g : ℕ → ℝ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun k => f k + g k) := by
  obtain ⟨c,s,hc,he⟩ := hf
  obtain ⟨d,t,hd,hf⟩ := hg
  refine ⟨c+d,max s t,add_nonneg hc hd,fun k => ?_⟩
  have one : 1 ≤ 1+(k:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((he k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_left _ _)) hc)) ((hf k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_right _ _)) hd)))

theorem mul {f g : ℕ → ℝ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun k => f k * g k) := by
  obtain ⟨c,s,hc,he⟩ := hf
  obtain ⟨d,t,hd,hf⟩ := hg
  refine ⟨c*d,s+t,mul_nonneg hc hd,fun k => ?_⟩
  calc
    _ = |f k| * |g k| := abs_mul _ _
    _ ≤ (c*(1+k)^s)*(d*(1+k)^t) := mul_le_mul (he k) (hf k) (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem pow {f : ℕ → ℝ} (hf : PolynomialBound f) (s : ℕ) :
    PolynomialBound (fun k => (f k)^s) := by
  induction s with
  | zero => simpa using const 1
  | succ s ih => simpa only [pow_succ] using ih.mul hf

theorem local_count (R K : ℕ) :
    PolynomialBound (fun k => ((K:ℝ)+1)*(1+((1+2*(k:ℝ))^R)^2)^K) :=
  (const _).mul (((const 1).add (((const 1).add ((const 2).mul argument)).pow R |>.pow 2)).pow K)

theorem survival {f : ℕ → ℝ} (hf : PolynomialBound f) {a p : ℝ} (gap : a<p) (hp : p ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, |f k| * Real.exp (a*k)*(1-p)^k ≤ c := by
  obtain ⟨b,s,hb,hbound⟩ := hf
  obtain ⟨c,hc,hexp⟩ := exponential_survival_envelope s gap hp
  refine ⟨b*c,mul_nonneg hb hc,fun k => ?_⟩
  calc
    _ ≤ (b*(1+k)^s)*Real.exp (a*k)*(1-p)^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound k) (Real.exp_pos _).le)
        (pow_nonneg (sub_nonneg.mpr hp) _)
    _ = b*((1+k)^s*Real.exp (a*k)*(1-p)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hexp k) hb

end PolynomialBound
end MatchingPTAS.LocalPatterns
