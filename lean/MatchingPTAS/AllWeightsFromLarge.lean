import MatchingPTAS.SmallRankController
import MatchingPTAS.WeightOutputFeasible
import MatchingPTAS.ConfidenceAllocation

/-! A single large-rank statement suffices for the probabilistic theorem.
The remaining code in the wrappers is fixed before seeing the graph. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength

def wrapped (hb : 20≤b) (n threshold shortRadius endRadius h : ℕ) (big : ℕ→Labeled n) : OnePass n :=
  let η := 1/(b:ℝ)
  let W := b^b
  let f := 1+η/(W:ℝ)
  have hf : 1<f := by
    have H : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
    dsimp [f,η,W];exact lt_add_of_pos_right _ (div_pos (by positivity) (by positivity))
  let bank := byHorizon n threshold shortRadius W big
  machine b (by omega) (polyUnknown bank f hf (2*n*(W*b*level b n h)) endRadius W)

/-- The sole performance hypothesis concerns dense, bounded-integer inputs
at their correct known horizon. Feasibility holds unconditionally. -/
theorem all_inputs_on_subgraphs (ε : ℝ) (he : 0<ε) :
    let b := max 20 ⌈11/ε⌉₊
    ∃ sRadius eRadius : ℕ, ∀n threshold h (δ : ℝ), 0<δ → 1/δ≤(2:ℝ)^h → ∀big : ℕ→Labeled n,
    ∀G : GraphInput n,
    (∀B : GraphInput n, B.edges⊆G.edges → IntegerInput B (b^b) → ∀P,Feasible B.edges P →
      (∀Q,Feasible B.edges Q → Q.card≤P.card) → threshold<P.card → 2*n*threshold<B.edges.card →
      1-Real.exp (-(level b n h:ℝ)) ≤ ((big B.edges.card).core.successProbability B (1-(1-1/(b:ℝ))^2)).toReal) →
      let A := wrapped (le_max_left 20 ⌈11/ε⌉₊) n threshold sRadius eRadius h big
      (∀M∈(A.output G).support,Feasible G.edges M) ∧ 1-δ≤(A.successProbability G ε).toReal := by
  intro b
  have hb : 20≤b := le_max_left _ _
  have br : 20≤(b:ℝ) := by exact_mod_cast hb
  have bp : 0<(b:ℝ) := by linarith
  have recip : 0<1/(b:ℝ) := by positivity
  have small : 1/(b:ℝ)≤1/20 := one_div_le_one_div_of_le (by norm_num) br
  have tol : 0<1-(1-1/(b:ℝ))^2 := by nlinarith [mul_pos recip (show 0<2-1/(b:ℝ) by linarith)]
  have Wpos : 0<b^b := Nat.pow_pos (by omega)
  obtain ⟨sRadius,short⟩ := fixed_from_large_here _ tol _ Wpos
  obtain ⟨eRadius,outer⟩ := polynomial_buffer_on_subgraphs b hb
  refine ⟨sRadius,eRadius,?_⟩
  intro n threshold h δ hd precision big G run A
  refine ⟨output_always_feasible G (by omega : 1<b) _,?_⟩
  let p := Real.exp (-(level b n h:ℝ))
  have ppos : 0<p := Real.exp_pos _
  have complete := outer G p p ppos.le ppos (byHorizon n threshold sRadius (b^b) big)
    (fun B sub weights=>short threshold big p ppos.le B weights (run B sub weights))
  dsimp only at complete
  rw [show quota n (1/(b:ℝ)) ((b^b:ℕ):ℝ) p=2*n*((b^b)*b*level b n h) from exact_quota ..] at complete
  change 1-(b*(b+Nat.log b n+1):ℕ)*(p+p)≤(A.successProbability G (11/(b:ℝ))).toReal at complete
  have confidence := sub_le_sub_left (share_bound b n h δ hd precision) 1
  have bigbase : 11/ε≤(b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 20 ⌈11/ε⌉₊)
  have loss : 11/(b:ℝ)≤ε := (div_le_iff₀ bp).mpr (by simpa [mul_comm] using (div_le_iff₀ he).mp bigbase)
  exact (confidence.trans complete).trans (success_monotone A G _ _ loss)

theorem all_inputs_from_large (ε : ℝ) (he : 0<ε) :
    let b := max 20 ⌈11/ε⌉₊
    ∃ sRadius eRadius : ℕ, ∀n threshold h (δ : ℝ), 0<δ → 1/δ≤(2:ℝ)^h → ∀big : ℕ→Labeled n,
    (∀G : GraphInput n, IntegerInput G (b^b) → ∀P,Feasible G.edges P →
      (∀Q,Feasible G.edges Q → Q.card≤P.card) → threshold<P.card →
      1-Real.exp (-(level b n h:ℝ)) ≤ ((big G.edges.card).core.successProbability G (1-(1-1/(b:ℝ))^2)).toReal) →
    ∀G : GraphInput n,
      let A := wrapped (le_max_left 20 ⌈11/ε⌉₊) n threshold sRadius eRadius h big
      (∀M∈(A.output G).support,Feasible G.edges M) ∧ 1-δ≤(A.successProbability G ε).toReal := by
  obtain ⟨L,T,one⟩:=all_inputs_on_subgraphs ε he
  refine ⟨L,T,?_⟩
  intro n threshold h δ hd conf big all G
  exact one n threshold h δ hd conf big G (fun B _ w P hp best high _=>all B w P hp best high)

end MatchingPTAS.WeightBlocks
