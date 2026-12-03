import MatchingPTAS.SamplingDyadicScale
import MatchingPTAS.PatternTruncation

/-! A concrete parameter choice gives the required one-vertex concentration
on the two degree-capped graphs. All random coordinates are physical labels. -/
namespace MatchingPTAS.Concentration
open LocalPatterns Finset

theorem scaled_estimator (R K : ℕ) {C A : ℚ} (hC : 0<C) (hA : 0<A) :
    ∃ M N₀ : ℕ, 0<M ∧ ∀ {n m N : ℕ}, N₀≤N →
      let t := dyadicCutoff M N
      let q := 1/(t:ℚ)
      ∀ (H J : Finset (Edge n)) (_ : Disjoint H J) (v : Fin n)
        (_ : ∀ w, (incident H w).card ≤ t) (_ : (incident J v).card ≤ N)
        (code : Edge n ↪ Fin m) (coef : NeighborTerm H J v R K → ℚ)
        (_ : ∀ i, |coef i| ≤ C),
        ∃ (hn : 0≤q) (hab : q+q≤1),
          let w := fun (i : NeighborTerm H J v R K) => coef i/(q^((tagSupport code i).card)*q)
          productMean (fun _ : Fin m => phaseLaw q q hn hn hab)
            (fun z => if (N:ℚ)/(A*t) ≤ |termSum w (tagSupport code) (tagCandidate code) z - ∑ i, coef i|
              then 1 else 0) ≤ 2*Real.exp (-Real.sqrt N) := by
  obtain ⟨M,T,hM,hT,expBound⟩ := one_scale_exponent R K (C:=(C:ℝ)) (A:=(A:ℝ))
    (by exact_mod_cast hC) (by exact_mod_cast hA)
  refine ⟨M,(2^M)^(T+2),hM,fun {n m N} hN => ?_⟩
  intro t q H J disjoint v hd hD code coef hc
  have large : T+2 ≤ t := dyadic_cutoff_large hM hN
  have hn : 0<N := (Nat.pow_pos (Nat.pow_pos (by decide)) (n:=T+2)).trans_le hN
  have brackets := dyadic_bracket hM hn
  have tq : (2:ℚ) ≤ t := by exact_mod_cast (show 2≤t by omega)
  have hp : 0<q := by dsimp [q]; positivity
  have hab : q+q ≤ 1 := by
    have tp : 0<(t:ℚ) := by linarith
    dsimp [q]
    rw [← add_div, div_le_one tp]
    linarith
  refine ⟨hp.le,hab,?_⟩
  let B := (1+2*t)^R
  let Vb := B*t
  have ballB (v : Fin n) : (ball H v R).card ≤ B := ball_card H v R (2*t)
    (fun w => (neighbors_card_le_twice_incident H w).trans (Nat.mul_le_mul_left _ (hd w)))
  have viewB (v : Fin n) : (view H v R).card ≤ Vb := view_card_le H v R B t (ballB v) hd
  have bound := bounded_graph_estimator_tail H J disjoint v R K B Vb N ballB viewB hD hn
    code q q C hp hp hab hC coef hc ((N:ℚ)/(A*t)) (by positivity)
  apply bound.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have exponent := expBound (t:=t) (N:=N) (by omega) brackets.1
  dsimp only at exponent ⊢
  push_cast
  dsimp [B,Vb,q] at *
  push_cast at *
  simpa only [neg_mul,neg_div] using neg_le_neg exponent

end MatchingPTAS.Concentration
