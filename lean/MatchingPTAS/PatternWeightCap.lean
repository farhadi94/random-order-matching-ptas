import MatchingPTAS.PatternCore

/-! The weights of vertex error events are polynomial in the maximum reference
degree. The same bound holds for every choice of the local labels and coins. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open LocalPatterns Concentration Finset
open scoped NNReal

theorem uniform_score_weight (P : Polynomial ℚ) (r d : ℕ) :
    ∃ (c : ℝ) (s : ℕ), 0<c ∧ ∀ {n : ℕ} (H : Finset (Edge n)) (D : ℕ)
      (_ : ∀ v, (incident H v).card ≤ D)
      (rule : Fin n → Finset (Edge n) → ℚ) (_ : ∀ v Q, |rule v Q| ≤ 1) (v : Fin n),
      1+|score P r d H v (rule v) - Eligibility.indicator (eligibleCore P r d H rule) v| ≤ c*(1+D)^s := by
  obtain ⟨F,poly,pos,growth⟩ := rawScore_growth P r ((1+2*d)^r*d)
  obtain ⟨c,s,hc,hcap⟩ := (PolynomialBound.const 2).add (poly.pow 2)
  refine ⟨c+1,s,by linarith,fun {n} H D hdeg rule hrule v => ?_⟩
  have nbr w := (neighbors_card_le_twice_incident H w).trans (Nat.mul_le_mul_left 2 (hdeg w))
  have ballB := ball_card H v (r+2) (2*D) nbr
  have mag := growth H v (rule v) (hrule v) D (fun w _ => hdeg w) ballB
  have hn : |score P r d H v (rule v)| ≤ (F D)^2 := by
    unfold score; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) mag 2
  have hi : |Eligibility.indicator (eligibleCore P r d H rule) v| ≤ 1 := by
    unfold Eligibility.indicator; split <;> norm_num
  have hs := (abs_sub _ _).trans (add_le_add hn hi)
  have sup : 2+(F D)^2 ≤ c*(1+D)^s := (le_abs_self _).trans (hcap D)
  linarith only [hs,sup,show 0 ≤ (1+(D:ℝ))^s by positivity]

theorem remaining_max_degree_tail (e : Fin m → Edge n) (p : ℝ≥0) (hp : p≤1) (D : ℕ) :
    productMean (fun _ : Fin m => sampleCoin p hp) (fun z =>
      if ∃ v, D < (incident (remaining e z) v).card then 1 else 0) ≤ n*(1-(p:ℝ))^(D+1) := by
  classical
  apply le_trans _ (hub_tail e p hp (D+1))
  apply product_mono
  intro z
  split_ifs <;> try norm_num
  rename_i bad absent
  obtain ⟨v,hv⟩ := bad
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hv)
  obtain ⟨he,ev⟩ := Finset.mem_filter.mp hg
  have active := ends_active he ev
  have hd := incident_remaining_bound e z v
  exact False.elim (absent ⟨v,by omega,(Finset.mem_filter.mp active).2⟩)

end MatchingPTAS.EndpointSample
