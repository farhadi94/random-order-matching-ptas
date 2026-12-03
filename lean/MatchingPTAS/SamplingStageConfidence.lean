import MatchingPTAS.SamplingScaledEstimator
import MatchingPTAS.SamplingMediumScale
import MatchingPTAS.SamplingDegreeScale

/-! At every candidate degree, a matching number polynomial in the confidence
logarithm suffices for the total weight of erroneous estimates to be small.
At large degrees use the single-vertex bound and at moderate degrees use
the physical influence of the stage on its joint error count. -/
noncomputable section
namespace MatchingPTAS.Concentration
open LocalPatterns Finset Real

theorem scale_error_weight (R K j h : ℕ) {C A : ℚ} (hC : 0<C) (hA : 0<A)
    {E c : ℝ} (hE : 0<E) (hc : 0<c) :
    ∃ (M N₀ : ℕ) (b : ℝ) (s : ℕ), 8≤M ∧ 0<b ∧ ∀ {n m N ℓ : ℕ} (r : ℝ),
      N₀≤N → 0<ℓ → b*(1+ℓ)^s ≤ r →
      let t := dyadicCutoff M N
      let q := 1/(t:ℚ)
      let u := (N:ℚ)/(A*t)
      ∀ (H J : Finset (Edge n)) (_ : Disjoint H J) (_ : 0<(H∪J).card)
        (_ : ((H∪J).card : ℝ)≤ E*r*N) (_ : ∀ w, (incident H w).card ≤ t)
        (_ : ∀ v, (incident J v).card ≤ N) (_ : ∀ v, (neighbors J v).card ≤ N)
        (code : Edge n ↪ Fin m) (coef : ∀ v, NeighborTerm H J v R K → ℚ)
        (_ : ∀ v i, |coef v i| ≤ C) (weight : Fin n → ℝ)
        (_ : ∀ v, 0≤weight v ∧ weight v≤c*(1+ℓ)^h)
        (_ : ∑ v, (weight v-1)^2 ≤ E*r),
        ∃ (hn : 0≤q) (hab : q+q≤1),
          let w (v) (i : NeighborTerm H J v R K) := coef v i/(q^((tagSupport code i).card)*q)
          let test (v : Fin n) (x : ℚ) := decide (u ≤ |x-∑ i,coef v i|)
          productMean (fun _ : Fin m => phaseLaw q q hn hn hab) (fun z =>
            if r/(N:ℝ)^j ≤ eventWeight weight (stageEvent H J R K code w test) z then 1 else 0)
            ≤ (1+2*n)*exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨M,T,h8,hM,_,powBudget⟩ := exponent_at_least R K 8 (C:=(C:ℝ)) (A:=(A:ℝ))
    (by exact_mod_cast hC) (by exact_mod_cast hA)
  obtain ⟨T₂,meanBudget⟩ := rare_degree_budget j (A:=5*E) (by positivity)
  obtain ⟨b,s,hb,medium⟩ := moderate_scale R j h hE hc
  refine ⟨M,max ((2^M)^(T+2)) T₂,b,s,h8,hb,?_⟩
  intro n m N ℓ r hN hℓ hr t q u H J disjoint nonempty card refDeg candDeg candNbr code coef hcoef weight hw hmoment
  have rpos : 0<r := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^s) hr
  have gate : (2^M)^(T+2) ≤ N := (le_max_left _ _).trans hN
  have hn : 0<N := (Nat.pow_pos (Nat.pow_pos (by decide)) (n:=T+2)).trans_le gate
  have npos : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  have large : T+2 ≤ t := dyadic_cutoff_large hM gate
  have tq : (2:ℚ)≤t := by exact_mod_cast (show 2≤t by omega)
  have hp : 0<q := by dsimp [q]; positivity
  have hab : q+q≤1 := by dsimp [q]; rw [← add_div, div_le_one (by linarith : 0<(t:ℚ))]; linarith
  refine ⟨hp.le,hab,?_⟩
  intro w test
  let μ := fun _ : Fin m => phaseLaw q q hp.le hp.le hab
  let B := (1+2*t)^R
  let Vb := B*t
  let V := ((N*(1+Vb):ℕ):ℝ)*((((1+B)*((K+1)*(1+Vb)^K):ℕ):ℝ)*(C:ℝ)/((q:ℝ)^K*(q:ℝ)))^2
  let W := c*(1+ℓ)^h
  let P := 2*exp (-2*(u:ℝ)^2/V)
  let err := stageEvent H J R K code w test
  have bracket := (dyadic_bracket hM hn).1
  have capB (v : Fin n) : (ball H v R).card≤B := ball_card H v R _ (fun w =>
    (neighbors_card_le_twice_incident H w).trans (Nat.mul_le_mul_left _ (refDeg w)))
  have viewB (v : Fin n) : (view H v R).card≤Vb := view_card_le H v R B t (capB v) refDeg
  have uPos : 0<u := by dsimp [u]; positivity
  have Wpos : 0<W := by dsimp [W]; positivity
  have tN : t≤N := (Nat.le_self_pow (Nat.ne_of_gt hM) t).trans bracket
  have P_bound : P≤2*exp (-sqrt N) := by
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    have ex := powBudget (t:=t) (N:=N) (by omega) bracket
    dsimp only at ex
    dsimp [u,V,B,Vb,q]
    push_cast at ex ⊢
    simpa only [neg_mul,neg_div] using neg_le_neg ex
  change productMean μ (fun z => if r/(N:ℝ)^j ≤ eventWeight weight err z then 1 else 0) ≤ _
  by_cases regime : N ≤ ℓ^2
  · let jump := r/(2*(N:ℝ)^j)
    have jumpPos : 0<jump := by dsimp [jump]; positivity
    have jcard : (J.card:ℝ) ≤ E*r*N :=
      (Nat.cast_le.mpr (card_le_card (subset_union_right (s₁:=H) (s₂:=J)))).trans card
    have data : (4*J.card + ∑ v, (weight v-1)^2 : ℝ) ≤ (5*E*(1+N))*r := by
      nlinarith [hmoment,jcard,mul_nonneg hE.le rpos.le,
        mul_nonneg (mul_nonneg hE.le rpos.le) npos.le]
    have expMean := meanBudget N ((le_max_right _ _).trans hN)
    have left : P*(4*J.card + ∑ v, (weight v-1)^2) ≤ jump := by
      calc
        _ ≤ (2*exp (-sqrt N))*((5*E*(1+N))*r) := mul_le_mul P_bound data
          (add_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (by positivity)
        _ = (2*exp (-sqrt N)*(5*E*(1+N)))*r := by ring
        _ ≤ (1/(2*(N:ℝ)^j))*r := mul_le_mul_of_nonneg_right expMean rpos.le
        _ = jump := by dsimp [jump]; ring
    have tail := bounded_stage_outliers H J disjoint R K B Vb N capB viewB candDeg candNbr hn
      code q q C hp hp hab hC coef hcoef weight W hw Wpos nonempty u uPos jump jumpPos.le
    have advance := product_mono μ (f:=fun z => if r/(N:ℝ)^j ≤ eventWeight weight err z then (1:ℝ) else 0)
      (g:= fun z => if P*(4*J.card + ∑ v, (weight v-1)^2)+jump ≤ eventWeight weight err z then 1 else 0) (by
        intro z
        have eq : r/(N:ℝ)^j = jump+jump := by dsimp [jump]; field_simp; ring
        rw [eq]
        split_ifs <;> try norm_num
        linarith)
    have Bsmall : B ≤ (1+2*N)^R := Nat.pow_le_pow_left (by omega) _
    have mBound := medium ℓ N B (H∪J).card hℓ hn regime Bsmall nonempty card Wpos (le_refl _) hr
    apply (advance.trans tail).trans (mBound.trans ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.exp_pos (-(ℓ:ℝ))).le]
  · have hi : (ℓ:ℝ) ≤ sqrt N := (Real.le_sqrt (Nat.cast_nonneg _) npos.le).mpr
      (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge regime)))
    have per (v : Fin n) : productMean μ (fun z => if err v z then 1 else 0) ≤ 2*exp (-sqrt N) := by
      have tail := bounded_graph_estimator_tail H J disjoint v R K B Vb N capB viewB (candDeg v) hn code
        q q C hp hp hab hC (coef v) (hcoef v) u uPos.le
      simpa only [err,stageEvent,test,decide_eq_true_eq,w,μ] using tail.trans P_bound
    have union := eventWeight_union μ weight err (t:=r/(N:ℝ)^j) (by positivity) per
    apply union.trans
    have ep := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hi)) (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith only [ep,Real.exp_pos (-(ℓ:ℝ))]

end MatchingPTAS.Concentration
