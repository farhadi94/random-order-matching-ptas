import MatchingPTAS.WeightManuscriptBase
import MatchingPTAS.WeightRetryTransferAbove
import MatchingPTAS.WeightRouterEOFFair

/-! Fit the precision of the fair-bit sampler to any physical implementation.
The guard can be chosen after fixing the tuning parameters; only then are
the retry budget and its logarithmic bound chosen. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength WeightBlocks OuterCut
open scoped Classical

def triesAt {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (b R H n h : ℕ) : ℕ :=
  let a:=t.fixed n
  retryExponent a.K R H 0 a.B (logBudget n (h+1))+2*(level b n h+1)

theorem tries_at_bound {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (b R H : ℕ) :
    ∃K : ℕ,∀n h,triesAt t b R H n h≤K*logBudget n (h+1) := by
  let a₀:=t.fixed 0
  refine ⟨retryExponent a₀.K R H 0 a₀.B 1+4*b+6,?_⟩
  intro n h
  let Λ:=logBudget n (h+1)
  have inc : logBudget n h≤Λ:=by dsimp [Λ,logBudget];omega
  have budget:=(retry_steps b n h).trans (Nat.mul_le_mul_left _ inc)
  have eq : retryExponent (t.fixed n).K R H 0 (t.fixed n).B Λ=retryExponent a₀.K R H 0 a₀.B 1*Λ:=by
    simp [retryExponent,a₀,TuningInput.fixed,TuningInput.program]
  change retryExponent (t.fixed n).K R H 0 (t.fixed n).B Λ+_≤_*Λ
  rw [eq]
  nlinarith only [budget]

def baseProgramAccurate (b : ℕ) (hb : 20≤b) (ε : ℝ) : Prop :=
  ∃(τ : ℚ)(t : TuningInput (b^b) τ)(short terminal : ℕ),∀need : ℕ,
    ∃Q R H K : ℕ,need≤Q ∧ ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      let attempts:=triesAt t b R H n h
      let big:=fun N=>t.fairLabeled t.rounds n (h+1) Q N attempts inputUnits
      let A:=wrapped hb n T short terminal h big
      attempts≤K*logBudget n (h+1) ∧ ∀G : GraphInput n,
        (∀M∈(A.output G).support,Feasible G.edges M) ∧ 1-δ≤(A.successProbability G ε).toReal

private theorem flexible_base_accuracy (ε e : ℝ) (pos : 0<e) (le : e≤ε)
    (b : ℕ) (hb : 20≤b) (eq : max 20 ⌈11/e⌉₊=b) : baseProgramAccurate b hb ε := by
  subst b
  obtain ⟨τ,t,Q₀,s,z,accuracy⟩:=retry_transfer_above e pos
  let I:=t.rounds
  refine ⟨τ,t,s,z,?_⟩
  intro need
  let Q:=max Q₀ need
  obtain ⟨_,_,H,R,coins⟩:=t.online_coins I Q
  obtain ⟨K,paid⟩:=tries_at_bound t (max 20 ⌈11/e⌉₊) R H
  refine ⟨Q,R,H,K,le_max_right _ _,?_⟩
  intro n hn δ hd one h T attempts big A
  refine ⟨paid n h,?_⟩
  have results:=accuracy Q (le_max_left _ _) n hn δ hd one big (by
    intro G _
    apply success_from_orders
    intro xs hx
    have card : xs.length=G.edges.card:=(PrefixOrders.order_length (S:=G.records) hx).trans (records_card G)
    have len : xs.length≤n^2:=by rw [card,pow_two];exact edge_count_cap G
    let event:=fun M=>decide (G.good (2*t.ε) M)
    have run:=(coins hn (h+1) (2*(level (max 20 ⌈11/e⌉₊) n h+1)) xs len inputUnits event).2
    rw [card] at run
    exact run)
  exact fun G=>⟨(results G).1,(results G).2.trans (success_monotone A G e ε le)⟩

theorem paper_precision (ε : ℝ) (pos : 0<ε) (small : ε<1) :
    baseProgramAccurate (paperBase ε) (paper_base ε pos small).1 ε := by
  let b:=paperBase ε
  obtain ⟨hb,le,eq,_⟩:=paper_base ε pos small
  have p : (0:ℝ)<b:=by exact_mod_cast (show 0<b by change 20≤b at hb;omega)
  exact flexible_base_accuracy ε (11/b) (div_pos (by norm_num) p) le b hb eq

end MatchingPTAS.CausalCall
