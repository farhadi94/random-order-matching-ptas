import MatchingPTAS.PolynomialBound
import MatchingPTAS.PatternScoreError
import MatchingPTAS.PatternCharge

/-! An accuracy-dependent bound on the squared score with a polynomial
prefactor independent of the approximation tolerance. -/
namespace MatchingPTAS.LocalPatterns

noncomputable def score (P : Polynomial ℚ) (r d : ℕ) (H : Finset (Edge n)) (v : Fin n)
    (rule : Finset (Edge n) → ℚ) : ℝ :=
  ((rawScore P (fun T => rule (view T v r)) ((1+2*d)^r*d) H : ℚ):ℝ)^2

noncomputable def answer (r d : ℕ) (H : Finset (Edge n)) (v : Fin n)
    (rule : Finset (Edge n) → ℚ) : ℝ := rule (view (trim H d) v r)

/-- The small prefactor is chosen independently of the input graph. The
residual exponential rate can be prescribed before choosing the polynomial. -/
theorem score_accurate (r d : ℕ) {b : ℝ} (hb : 0<b) :
    ∃ F : ℕ → ℝ, PolynomialBound F ∧ (∀ k, 0 ≤ F k) ∧
      ∀ {ξ : ℝ}, 0<ξ → ξ≤1 → ∃ P : Polynomial ℚ,
        ∀ {n : ℕ} (H : Finset (Edge n)) (v : Fin n) (rule : Finset (Edge n) → ℚ)
          (_ : ∀ Q, rule Q=0 ∨ rule Q=1) (k : ℕ),
          (∀ w ∈ ball H v (r+2), (incident H w).card ≤ k) →
          (ball H v (r+2)).card ≤ (1+2*k)^(r+2) →
          |score P r d H v rule - answer r d H v rule| ≤ ξ*F k*Real.exp (b*k) := by
  let K := (1+2*d)^r*d
  let L := 2*K
  let a := b/(2*((L:ℝ)+1))
  have ha : 0<a := by dsimp [a]; positivity
  let count := fun k : ℕ => ((K:ℝ)+1)*(1+((1+2*(k:ℝ))^(r+2))^2)^K
  let G := fun k => count k * ((2:ℝ)^K*3^L)
  have poly : PolynomialBound G := (PolynomialBound.local_count (r+2) K).mul (PolynomialBound.const _)
  have hG (k) : 0 ≤ G k := by dsimp [G,count]; positivity
  refine ⟨fun k => 2*G k+(G k)^2, ((PolynomialBound.const 2).mul poly).add (poly.pow 2),
    fun k => by dsimp; positivity,fun {ξ} hξ hξ1 => ?_⟩
  obtain ⟨P,approx⟩ := root_approximation d r ha hξ hξ1
  refine ⟨P,fun H v rule hr k hdeg hball => ?_⟩
  let f := fun T => rule (view T v r)
  let x := ((rawScore P f K H : ℚ):ℝ)
  let y := answer r d H v rule
  let t := (L:ℝ)*(a*k)
  have small (Q) : |rule Q| ≤ 1 := (hr Q).elim (fun h => by simp [h]) (fun h => by simp [h])
  have grow := ball_grows H v (Nat.le_succ (r+1))
  have countBound : ((Concentration.smallSupports (view H v (r+1)) K).card:ℝ) ≤ count k := by
    have sz := (Finset.card_le_card grow).trans hball
    have vv := (view_card_le_sq H v (r+1)).trans (Nat.pow_le_pow_left sz 2)
    have cc := (Concentration.smallSupports_card (view H v (r+1)) K).trans
      (Nat.mul_le_mul_left (K+1) (Nat.pow_le_pow_left (Nat.add_le_add_left vv 1) K))
    dsimp [count]
    exact_mod_cast cc
  have e : |x-y| ≤ ξ*(G k*Real.exp t) := by
    apply (approx H v rule small k (fun w hw => hdeg w (grow hw))).trans
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right countBound (by positivity : (0:ℝ) ≤ 2^K))
      (by positivity : 0 ≤ ξ*3^L*Real.exp t))
    apply le_of_eq
    dsimp [G]; ring
  have binary : y=0 ∨ y=1 := by rcases hr (view (trim H d) v r) with h|h <;> simp [y,answer,h]
  have tpos : 0 ≤ t := by dsimp [t]; positivity
  have rate : 2*(L:ℝ)*a ≤ b := by
    dsimp [a]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have le : 2*t ≤ b*k := by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) k)]
  have exp2 : (Real.exp t)^2 = Real.exp (2*t) := by rw [pow_two,← Real.exp_add]; congr 1; ring
  have step1 := Real.exp_le_exp.mpr (show t ≤ b*k by linarith)
  have step2 := Real.exp_le_exp.mpr le
  change |x^2-y| ≤ _
  refine (square_error_of_binary binary hξ.le hξ1 (mul_nonneg (hG k) (Real.exp_pos _).le) e).trans ?_
  change _ ≤ (ξ*(2*G k+(G k)^2))*Real.exp (b*k)
  rw [mul_assoc ξ (2*G k+(G k)^2)]
  apply mul_le_mul_of_nonneg_left _ hξ.le
  rw [mul_pow, exp2,add_mul]
  have one := mul_le_mul_of_nonneg_left step1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hG k))
  have two := mul_le_mul_of_nonneg_left step2 (sq_nonneg (G k))
  linarith only [one,two]

end MatchingPTAS.LocalPatterns
