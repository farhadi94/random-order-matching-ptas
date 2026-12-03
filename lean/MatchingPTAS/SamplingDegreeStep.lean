import MatchingPTAS.SamplingDegreeScale
import MatchingPTAS.SamplingDegreeBudget
import MatchingPTAS.SamplingMediumScale

/-! A degree-removal step at the same dyadic rate as the two estimation
intervals. The polynomial confidence threshold is uniform in the graph size
and in the current degree scale. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset Real
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

theorem positive_nextHeavy_has_survivor (l r : Fin m → V) (w : V → ℝ)
    {t d : ℝ} (hd : 0≤d) (z : Fin m → Option Bool) (h : 0<nextHeavy l r w t d z) :
    ∃ v, d < (incidentEdges l r v).card ∧ sampledDegree (incidentEdges l r v) z ≤ t := by
  by_contra none
  have zero : nextHeavy l r w t d z=0 := by
    apply Finset.sum_eq_zero; intro v _
    apply if_neg
    intro hi
    apply none
    exact ⟨v,hi.trans_le (by exact_mod_cast next_degree_le l r t z v),
      positive_next_degree_passes l r t z v (by exact_mod_cast hd.trans_lt hi)⟩
  linarith

theorem degree_step_confidence (j h : ℕ) {E c : ℝ} (hE : 0<E) (hc : 0<c) :
    ∃ (N₀ : ℕ) (b : ℝ) (s : ℕ), 0<b ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {m M N ℓ : ℕ} {rank D d : ℝ},
      8≤M → N₀≤N → (2^M)^6≤N → 0<ℓ → b*(1+ℓ)^s≤rank →
      0<D → 3*D/4≤d → N/4≤d → d≤N →
      ∀ (l r : Fin m → V) (_ : 0<m) (_ : (m:ℝ)≤E*rank*N)
        (w : V → ℝ) (_ : ∀ v,0≤w v ∧ w v≤c*(1+ℓ)^h) (_ : ∑ v,(w v-1)^2≤E*rank),
        let q := 1/(dyadicCutoff M N:ℚ)
        ∃ (hq : 0<q) (hq' : q≤1),
          productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq.le (by simpa using hq'))
            (fun z => if rank/(N:ℝ)^j ≤ nextHeavy l r w ((q:ℝ)*D/2) d z then 1 else 0)
              ≤ (1+Fintype.card V)*exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨N₀,small⟩ := rare_degree_budget j (A:=153*E) (by positivity)
  obtain ⟨b,s,hb,moderate⟩ := moderate_scale 0 j (h+5) hE (c:=10*c) (by positivity)
  refine ⟨N₀,b,s,hb,?_⟩
  intro V _ _ m M N ℓ rank D d h8 hN gate hl enough Dpos dD dN upto l r mpos size w hw sq q
  let t := dyadicCutoff M N
  have hM : 0<M := by omega
  have tn : 6≤t := dyadic_cutoff_large hM gate
  have tp : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have npos : 0<N := (Nat.pow_pos (Nat.pow_pos (by decide)) (n:=6)).trans_le gate
  have np : 0<(N:ℝ) := Nat.cast_pos.mpr npos
  have lp : 0<(ℓ:ℝ) := Nat.cast_pos.mpr hl
  have rp : 0<rank := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^s) enough
  have dp : 0<d := by linarith
  have bracket := (dyadic_bracket hM npos).1
  have qt : (q:ℝ)=1/(t:ℝ) := by simp [q,t]
  have qpos : 0<q := by dsimp [q,dyadicCutoff]; positivity
  have qcap : q≤1 := by
    change 1/(t:ℚ)≤1
    apply (div_le_one (by exact_mod_cast (show 0<t by omega))).mpr
    exact_mod_cast (show 1≤t by omega)
  refine ⟨qpos,qcap,?_⟩
  have decay : sqrt N ≤ (q:ℝ)^2*d/9 := qt ▸ degree_exponent tn h8 bracket dN
  let μ := fun _ : Fin m => phaseLaw 0 q le_rfl qpos.le (by simpa using qcap)
  let θ := (q:ℝ)*D/2
  let x := rank/(N:ℝ)^j
  have xp : 0<x := by dsimp [x]; positivity
  change productMean μ (fun z => if x ≤ nextHeavy l r w θ d z then 1 else 0) ≤ _
  by_cases regime : N≤ℓ^2
  · let W := c*(1+(ℓ:ℝ))^h
    let K := d+9*(ℓ:ℝ)*(t:ℝ)^2
    let u := rank/(2*(N:ℝ)^j)
    have Wp : 0<W := by dsimp [W]; positivity
    have dK : d≤K := by dsimp [K]; exact le_add_of_nonneg_right (by positivity)
    have Kp : 0<K := dp.trans_le dK
    have tbound : (t:ℝ)^2 ≤ N := by
      exact_mod_cast (Nat.pow_le_pow_right (show 0<t by omega) (show 2≤M by omega)).trans bracket
    have dcap : 4*(m:ℝ)/d ≤ 16*E*rank := by
      rw [div_le_iff₀ dp]
      nlinarith only [size,mul_le_mul_of_nonneg_left dN (show 0≤16*E*rank by positivity)]
    have cent : (9/(q:ℝ)^2)*exp (-(q:ℝ)^2*d/9)*(4*m/d + ∑ v,(w v-1)^2) ≤ u := by
      have ec := exp_le_exp.mpr (neg_le_neg decay)
      rw [show -((q:ℝ)^2*d/9)= -(q:ℝ)^2*d/9 by ring] at ec
      rw [qt] at ec ⊢
      have coeff : (9:ℝ)/(1/(t:ℝ))^2=9*(t:ℝ)^2 := by field_simp
      rw [coeff]
      have bd := small N hN
      calc
        _ ≤ (9*N*exp (-sqrt N))*(17*E*rank) := mul_le_mul (mul_le_mul (by linarith : 9*(t:ℝ)^2≤9*N) ec (exp_pos _).le (by positivity))
          (by linarith only [dcap,sq]) (by positivity) (by positivity)
        _ ≤ (2*exp (-sqrt N)*(153*E*(1+N)))*rank := by
          nlinarith only [mul_nonneg (mul_nonneg (exp_pos (-sqrt N)).le hE.le) rp.le,
            mul_nonneg (mul_nonneg (mul_nonneg (exp_pos (-sqrt N)).le hE.le) rp.le) np.le]
        _ ≤ _ := by simpa [u,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_right bd rp.le
    have hcK : W*K ≤ (10*c)*(1+(ℓ:ℝ))^(h+5) := by
      have ln : (N:ℝ) ≤ (ℓ:ℝ)^2 := by exact_mod_cast regime
      have maxK : K ≤ 10*(1+(ℓ:ℝ))^5 := by
        dsimp [K]
        nlinarith only [upto,ln,mul_le_mul_of_nonneg_left (tbound.trans ln) lp.le,
          pow_nonneg lp.le 5,pow_nonneg lp.le 4,pow_nonneg lp.le 3,sq_nonneg (ℓ:ℝ),lp]
      have large := mul_le_mul_of_nonneg_left maxK Wp.le
      dsimp [W] at large ⊢
      rw [pow_add]; linarith only [large]
    have Mbound := moderate ℓ N 0 m hl npos regime (by simp) mpos size (mul_pos Wp Kp) hcK enough
    have med : exp (-u^2/(2*m*(W*K)^2)) ≤ exp (-(ℓ:ℝ)) := by
      convert Mbound using 2 <;> norm_num [u] <;> ring
    have cut : (ℓ:ℝ) ≤ (2/9:ℝ)*(q:ℝ)^2*K := by
      dsimp [K]; rw [qt]; field_simp; nlinarith only [dp, mul_nonneg lp.le (sq_nonneg (t:ℝ))]
    have rareK := exp_le_exp.mpr (neg_le_neg cut)
    have H := next_heavy_explicit l r w W Wp hw q qpos qcap D d K Dpos dD dK mpos u (by dsimp [u]; positivity)
    apply le_trans _ (H.trans ?_)
    · apply product_mono; intro z
      have eq : x=u+u := by dsimp [x,u]; ring
      dsimp only [θ] at *
      split_ifs with hit miss <;> try norm_num
      linarith only [cent,eq,hit,miss]
    · have tailK := mul_le_mul_of_nonneg_left rareK (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
      rw [add_mul,one_mul]
      simpa only [neg_mul] using add_le_add med tailK
  · have sN : (ℓ:ℝ) ≤ sqrt N := (Real.le_sqrt lp.le np.le).mpr (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge regime)))
    have cut : (ℓ:ℝ) ≤ (2/9:ℝ)*(q:ℝ)^2*d := by linarith only [sN,decay,lp]
    have tail := huge_degree_union l r q qpos.le qcap D d Dpos dD
    apply le_trans _ (tail.trans ?_)
    · apply product_mono; intro z
      split_ifs with heavy any <;> try norm_num
      exact False.elim (any (positive_nextHeavy_has_survivor l r w dp.le z (xp.trans_le heavy)))
    · have rare := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg cut)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
      simpa only [neg_mul] using rare.trans (show (Fintype.card V:ℝ)*exp (-(ℓ:ℝ)) ≤ (1+Fintype.card V)*exp (-(ℓ:ℝ)) by
        nlinarith only [exp_pos (-(ℓ:ℝ))])

end MatchingPTAS.Concentration
