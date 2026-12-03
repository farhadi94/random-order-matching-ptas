import MatchingPTAS.SamplingTerminalScale

/-! # All training scales of the finite acquisition call -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration

/-- With B chosen after the score estimator, all signed-estimator tolerances,
weighted first-error charges, and false low-degree counts are uniformly small
for the actual rounded degree sequence. The last vertex set has its own
terminal scale and receives no extra update. -/
theorem finite_training_budgets (M j : ℕ) (ρ A : ℚ) (H κ α floor : ℝ)
    (hm : 0<M) (hj : 0<j) (hrho : 1<ρ) (ha : 0<A) (hh : 0≤H) (hκ : 0<κ) (hα : 0<α) :
    ∃ B₀ : ℕ, floor≤B₀ ∧ 1≤B₀ ∧ ∀ (B : ℚ), (B₀:ℚ)≤B → ∀ (N : ℕ) (r : ℝ), 0≤r →
    let D i := horizonDegree M (N+1) B ρ i
    let K i := degreeBound (D i)
    let a i := (A:ℝ)/(D i:ℝ)
    let c i := (⌈D i⌉₊:ℝ)
    let tol i := a i*((K i:ℝ)/((A:ℝ)*dyadicCutoff M (K i)))
    let cost i := H*r/(K i:ℝ)^j
    let tail i := r/(K i:ℝ)^(2*j)
    let low i := r/(K i:ℝ)^j
    prefixLoad tol N≤κ ∧
    (∑ i∈range N,cost i*(1+3+tailAllowance a c N i))+(∑ i∈range N,a i*tail i)≤κ*r/2 ∧
    (∑ i∈range N,low i)≤κ*r/2 ∧ prefixLoad a N≤1 ∧
    (∑ i∈range (N+1),tail i)≤κ*r/2 ∧
    (∑ i∈range (N+1),1/(dyadicCutoff M (K i):ℝ))≤α := by
  let x := 1/(ρ:ℝ)
  have rhoR : (1:ℝ)<ρ := by exact_mod_cast hrho
  have hx : 0≤x := by dsimp [x]; positivity
  have hx' : x<1 := (div_lt_one (zero_lt_one.trans rhoR)).mpr rhoR
  have ar : (0:ℝ)<A := by exact_mod_cast ha
  obtain ⟨B₀,fl,one,choice⟩ := exists_final_base (A:ℝ) H floor κ α x ar.le hh hκ hα hx hx'
  refine ⟨B₀,fl,one,?_⟩
  intro B hB N r hr D K a c tol cost tail low
  have hb : (1:ℚ)≤B := (show (1:ℚ)≤B₀ by exact_mod_cast one).trans hB
  have br : (0:ℝ)<B := by exact_mod_cast zero_lt_one.trans_le hb
  have cut := choice (B:ℝ) (by exact_mod_cast hB)
  have env (i : ℕ) := rounded_stage M (N+1) i j B ρ A r H hb hrho hm hj ha hr hh
  have fade (i : ℕ) : x^(N+1-1-i)≤x^(N-1-i) := pow_le_pow_of_le_one hx hx'.le (by omega)
  have aCap (i : ℕ) : a i≤((A:ℝ)/(B:ℝ))*x^(N-1-i) := by
    let y := B*ρ^(N+1-1-i)
    have y1 : 1≤y := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hrho.le)
    have yd : y≤D i := by change y≤y^M; simpa only [pow_one] using pow_le_pow_right₀ y1 hm
    have yr : (0:ℝ)<y := by exact_mod_cast zero_lt_one.trans_le y1
    have h := div_le_div_of_nonneg_left ar.le yr (show (y:ℝ)≤(D i:ℝ) by exact_mod_cast yd)
    apply h.trans
    have e : (A:ℝ)/(y:ℝ) = ((A:ℝ)/(B:ℝ))*x^(N+1-1-i) := by
      dsimp [y,x]; push_cast; rw [div_pow,one_pow]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (fade i) (div_nonneg ar.le br.le)
  have adapt (C : ℝ) (hn : 0≤C) (i : ℕ) : C*(x^(N+1-1-i)/(B:ℝ)) ≤ (C/(B:ℝ))*x^(N-1-i) := by
    calc _ = (C/(B:ℝ))*x^(N+1-1-i) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (fade i) (div_nonneg hn br.le)
  have sums := cumulative_envelopes N a c tol cost tail low B A H r x br ar.le hh hr hx hx'
    (fun i _ => ⟨(env i).2.1,(env i).2.2.1⟩) (fun i _ => (env i).2.2.2.2.2.2.trans (adapt 8 (by norm_num) i))
    (fun i _ => (env i).2.2.2.2.1.trans (adapt (H*r) (mul_nonneg hh hr) i))
    (fun i _ => (env i).2.2.2.2.2.1.trans (adapt ((A:ℝ)*r) (mul_nonneg ar.le hr) i))
    (fun i _ => (env i).2.2.2.1.trans (adapt r hr i)) 3 (by norm_num)
  have weights := decreasing_error_sum N a ((A:ℝ)/(B:ℝ)) x (div_nonneg ar.le br.le) hx hx' (fun i _ => aCap i)
  have finalTail (i : ℕ) (_ : i<N+1) : tail i ≤ (r/(B:ℝ))*x^(N+1-1-i) := by
    have eh := rounded_stage M (N+1) i (2*j) B ρ A r H hb hrho hm (by omega) ha hr hh
    exact eh.2.2.2.1.trans_eq (by ring)
  have ts := decreasing_error_sum (N+1) tail (r/(B:ℝ)) x (div_nonneg hr br.le) hx hx' finalTail
  have frac := training_fraction M (N+1) B ρ hm (zero_lt_one.trans_le hb) hrho K (by
    intro i _
    change D i≤(2*⌈D i⌉₊:ℕ)
    push_cast
    have d1 : 1≤D i := by exact_mod_cast (env i).1
    linarith [Nat.le_ceil (D i)])
  obtain ⟨tolCut,timeCut,rateCut,rankCuts⟩ := cut
  obtain ⟨lowCut,ledgerCut⟩ := rankCuts r hr
  refine ⟨sums.1.trans tolCut,sums.2.1.trans ledgerCut,sums.2.2.trans lowCut,?_,?_,?_⟩
  · exact weights.trans ((div_div _ _ _).le.trans rateCut)
  · exact ts.trans ((div_div _ _ _).le.trans lowCut)
  · exact frac.trans ((div_div _ _ _).le.trans timeCut)

end MatchingPTAS.Acquisition
