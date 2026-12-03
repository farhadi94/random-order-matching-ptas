import MatchingPTAS.SamplingDegreeStep
import MatchingPTAS.SamplingLowDegrees

/-! The same degree-test interval also removes few vertices of true degree
at most one quarter of the current threshold. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset Real
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

theorem low_step_confidence (j : ℕ) {E : ℝ} (hE : 0<E) :
    ∃ (N₀ : ℕ) (b : ℝ) (s : ℕ), 0<b ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {m M N ℓ : ℕ} {rank D : ℝ},
      8≤M → N₀≤N → (2^M)^6≤N → 0<ℓ → b*(1+ℓ)^s≤rank → N/4≤D →
      ∀ (l r : Fin m → V) (_ : 0<m) (_ : (m:ℝ)≤E*rank*N) (G : Finset V)
        (_ : ∀ v∈G,0<(incidentEdges l r v).card ∧ ((incidentEdges l r v).card:ℝ)≤D/4),
        let q := 1/(dyadicCutoff M N:ℚ)
        ∃ (hq : 0<q) (hq' : q≤1),
          productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq.le (by simpa using hq'))
            (fun z => if rank/(N:ℝ)^j ≤ ((G.filter (fun v => (q:ℝ)*D/2<sampledDegree (incidentEdges l r v) z)).card:ℝ)
              then 1 else 0) ≤ (1+Fintype.card V)*exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨N₀,small⟩ := rare_degree_budget j (A:=2*E) (by positivity)
  obtain ⟨b,s,hb,moderate⟩ := moderate_scale 0 j 0 hE (c:=1) zero_lt_one
  refine ⟨N₀,b,s,hb,?_⟩
  intro V _ _ m M N ℓ rank D h8 hN gate hl enough dN l r hm size G g q
  let t := dyadicCutoff M N
  have hM : 0<M := by omega
  have ts : 6≤t := dyadic_cutoff_large hM gate
  have npos : 0<N := (Nat.pow_pos (Nat.pow_pos (by decide)) (n:=6)).trans_le gate
  have np : 0<(N:ℝ) := Nat.cast_pos.mpr npos
  have dp : 0<D := by linarith
  have rp : 0<rank := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^s) enough
  have qpos : 0<q := by dsimp [q,dyadicCutoff]; positivity
  have qcap : q≤1 := by
    change 1/(t:ℚ)≤1
    apply (div_le_one (by exact_mod_cast (show 0<t by omega))).mpr
    exact_mod_cast (show 1≤t by omega)
  refine ⟨qpos,qcap,?_⟩
  have decay : sqrt N ≤ (q:ℝ)^2*D/9 := by
    simpa only [q,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using degree_exponent ts h8 (dyadic_bracket hM npos).1 dN
  let μ := fun _ : Fin m => phaseLaw 0 q le_rfl qpos.le (by simpa using qcap)
  let bad (v : V) (z : Fin m → Option Bool) := decide (v∈G ∧ (q:ℝ)*D/2<sampledDegree (incidentEdges l r v) z)
  let cnt (z : Fin m → Option Bool) := ((G.filter (fun v => (q:ℝ)*D/2<sampledDegree (incidentEdges l r v) z)).card:ℝ)
  let x := rank/(N:ℝ)^j
  have xp : 0<x := by dsimp [x]; positivity
  have shr : exp (-(q:ℝ)^2*D/2) ≤ exp (-sqrt N) :=
    exp_le_exp.mpr (by linarith only [decay,sqrt_nonneg (N:ℝ)])
  change productMean μ (fun z => if x≤cnt z then 1 else 0) ≤ _
  by_cases regime : N≤ℓ^2
  · let u := rank/(2*(N:ℝ)^j)
    have gc : G.card ≤ 2*m := calc
      G.card = ∑ _∈G,1 := by simp
      _ ≤ ∑ v∈G,(incidentEdges l r v).card := Finset.sum_le_sum (fun v hv => (g v hv).1)
      _ ≤ ∑ v,(incidentEdges l r v).card := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ _ := degree_sum_le l r
    have count : (G.card:ℝ) ≤ 2*(E*(1+N))*rank := by
      have hgc : (G.card:ℝ) ≤ 2*m := by exact_mod_cast gc
      nlinarith only [size,hgc,mul_nonneg hE.le rp.le]
    have budget := mul_le_mul_of_nonneg_right (small N hN) rp.le
    have center : (G.card:ℝ)*exp (-(q:ℝ)^2*D/2) ≤ u := calc
      _ ≤ (2*(E*(1+N))*rank)*exp (-sqrt N) := mul_le_mul count shr (exp_pos _).le (by positivity)
      _ ≤ (2*exp (-sqrt N)*(2*E*(1+N)))*rank := by
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hE.le (by positivity : 0≤1+(N:ℝ))) rp.le) (exp_pos (-sqrt N)).le]
      _ ≤ _ := by simpa [u,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using budget
    have H := low_degree_removal_count l r G q qpos.le qcap D dp g hm u (by dsimp [u]; positivity)
    have med := moderate ℓ N 0 m hl npos regime (by simp) hm size (W:=1) zero_lt_one (by simp) enough
    have tail : exp (-u^2/(2*m)) ≤ exp (-(ℓ:ℝ)) := by convert med using 2 <;> norm_num [u] <;> ring
    apply le_trans _ (H.trans (tail.trans ?_))
    · apply product_mono; intro z
      have eq : x=u+u := by dsimp [x,u]; ring
      dsimp only [cnt] at *
      split_ifs with h₁ h₂ <;> try norm_num
      linarith only [eq,center,h₁,h₂]
    · nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (exp_pos (-(ℓ:ℝ))).le]
  · have sN : (ℓ:ℝ) ≤ sqrt N := (Real.le_sqrt (Nat.cast_nonneg _) np.le).mpr (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge regime)))
    have per (v : V) : productMean μ (fun z => if bad v z then 1 else 0) ≤ exp (-sqrt N) := by
      by_cases hv : v∈G
      · simpa only [bad,hv,true_and,decide_eq_true_eq,μ] using
          (low_degree_removed q qpos.le qcap (incidentEdges l r v) D dp (g v hv).1 (g v hv).2).trans shr
      · simp [bad,hv,productMean_explicit,exp_nonneg]
    let equiv := Fintype.equivFin V
    have rare := eventWeight_union μ (fun _ : Fin (Fintype.card V) => 1)
      (fun i => bad (equiv.symm i)) xp (fun i => per (equiv.symm i))
    have eq z : eventWeight (fun _ : Fin (Fintype.card V) => 1) (fun i => bad (equiv.symm i)) z = cnt z := by
      unfold eventWeight
      simp only [one_mul]
      rw [Equiv.sum_comp equiv.symm (fun v => if bad v z then (1:ℝ) else 0)]
      dsimp [bad,cnt]
      simp [Finset.filter_and]
      congr 1
      ext v
      simp
    simp_rw [eq] at rare
    apply rare.trans
    have ep := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg sN)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
    nlinarith only [ep,exp_pos (-(ℓ:ℝ))]

end MatchingPTAS.Concentration
