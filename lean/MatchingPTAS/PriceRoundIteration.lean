import MatchingPTAS.PriceRoundParameters

/-! A fixed number of successful weighted bipartite rounds returns an
actual stored matching within the prescribed additive error. -/
namespace MatchingPTAS.PriceRound
open Finset MatchingPTAS.Price RoundData
variable {n : ℕ}

noncomputable def roundCount (W : ℕ) (τ β : ℝ) : ℕ :=
  ⌈2*(1+2*τ)/roundGain W τ β⌉₊ + 1

noncomputable def testGraph (a : RoundData n) (τ : ℝ) (p : Test a.W τ)
    (z : Fin n → ℝ) : Finset (Edge n) := by
  classical exact a.candidates.filter (Pass a.W τ p a.side a.wr z)

/-- A lower bound on the realized unweighted optimum of each retained
test graph suffices for the capture premise. This uses the model's actual
`optimumWeight`, with the sampler's own additive-error scale r ≤ ω. -/
theorem capture_of_test_optima (a : RoundData n) (τ β r : ℝ) (ht : 0 < τ)
    (hb : 0 ≤ β) (hr : r ≤ a.omega) (z : Fin n → ℝ)
    (sample : ∀ p : Test a.W τ,
      β*(optimumWeight (testGraph a τ p z) (fun _ => 1):ℝ) ≤
      (optimumWeight (testGraph a τ p z ∩ a.Kplus) (fun _ => 1):ℝ)+(β*a.mu τ/4)*r) :
    a.Capture τ β z := by
  classical
  intro p M hm hpass
  let A := testGraph a τ p z
  let N := optimumMatching (A ∩ a.Kplus) (fun _ => 1)
  have hA : Feasible A M := ⟨fun e he => mem_filter.mpr ⟨hm.1 he,hpass e he⟩,hm.2⟩
  have hN : Feasible (A ∩ a.Kplus) N := (optimumMatching_spec _ _).1
  have hN' (e) (he : e ∈ N) : e ∈ A := (mem_inter.mp (hN.1 he)).1
  refine ⟨N,⟨fun e he => (mem_filter.mp (hN' e he)).1,hN.2⟩,
    fun e he => (mem_inter.mp (hN.1 he)).2,fun e he => (mem_filter.mp (hN' e he)).2,?_⟩
  have hc : (M.card:ℝ) ≤ (optimumWeight A (fun _ => 1):ℝ) := by
    have hq : (M.card:ℚ) ≤ optimumWeight A (fun _ => 1) := by
      rw [← unitWeight M]
      exact (optimumMatching_spec _ _).2 M hA
    simpa using (Rat.cast_le (K := ℝ)).2 hq
  have hn : (optimumWeight (A ∩ a.Kplus) (fun _ => 1):ℝ)=(N.card:ℝ) := by
    simp [optimumWeight,unitWeight,N]
  have hμ := a.mu_pos τ ht
  have hs := sample p
  change β*(optimumWeight A (fun _ => 1):ℝ) ≤
    (optimumWeight (A ∩ a.Kplus) (fun _ => 1):ℝ)+(β*a.mu τ/4)*r at hs
  rw [hn] at hs
  exact (mul_le_mul_of_nonneg_left hc hb).trans
    (hs.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hr (by positivity))))

private theorem opt_nonneg (G : Finset (Edge n)) (w : Edge n → ℕ) : 0 ≤ opt G w := by
  unfold opt mass
  positivity

private theorem opt_mono {B C : Finset (Edge n)} (w : Edge n → ℕ) (h : B ⊆ C) :
    opt B w ≤ opt C w := by
  apply mass_le_opt
  have hf := (optimumMatching_spec B (fun e => (w e:ℚ))).1
  exact ⟨hf.1.trans h,hf.2⟩

private theorem old_cap (a : RoundData n) (m k : ℝ) (hm : 0 ≤ m) :
    potential a.old a.wr m k a.W (by positivity) ≤ (1+m*a.W/2)*a.omega := by
  have hG : a.old ⊆ a.G := fun _ he => a.plus_sub (a.old_sub (mem_filter.mp he).1)
  have h := BipartiteDual.potential_le_optimum a.old a.side a.w a.W
    (fun _ he => (mem_filter.mp he).2.1) (fun e he => (a.weights e (hG he)).2) m k hm
  rw [weight_cast] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_left (opt_mono a.w hG) (by positivity)

private theorem potential_nonneg (a : RoundData n) (m k : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k) :
    0 ≤ potential a.old a.wr m k a.W (by positivity) := by
  have hbox := (exists_price_minimum a.old a.wr m k a.W (by positivity)).choose_spec.1
  exact (sum_nonneg (fun v _ => (hbox v).1)).trans
    (prices_le_potential _ _ _ _ _ hm hk _)

/-- The input, weights and benchmark are fixed; masks and degree bounds
may be chosen adaptively. Consecutive rounds link through the actual stored
eligible edges. The radius is picked before the graph, as a function of the
degree bound. The theorem assumes each sampling guarantee and prefix loss
only through the fixed round count. -/
theorem terminal_matching (W : ℕ) (hW : 0 < W) (τ β : ℝ) (hτ : 0 < τ)
    (hτ' : τ ≤ 1/32) (hb : 0 < β) :
    let m := 4*τ/W
    let k := 1/τ
    let N := roundCount W τ β
    ∃ radius : ℕ → ℕ, ∀ {n : ℕ} (G Q : Finset (Edge n)) (w : Edge n → ℕ)
      (a : ℕ → RoundData n) (degree : ℕ → ℕ),
      (∀ i, (a i).G=G ∧ (a i).w=w ∧ (a i).W=W) →
      (∀ i < N, (a i).newGraph = (a (i+1)).old) →
      (∀ i ≤ N, Feasible (select G (a i).F (a i).side) Q) →
      (∀ i < N, ∀ v, (incidentEdges (a i).view v).card ≤ degree i) →
      (∀ i < N, mass w Q ≤ mass w (Q ∩ ((a i).K ∪ (a i).J))+τ*opt G w) →
      (∀ i < N, ((a i).Y.card:ℝ) ≤ tolerance W τ β*opt G w) →
      (∀ i < N, (a i).Capture τ β (priceIterates (a i).view (a i).wr W
        (1/(m+k*degree i)) m k (radius (degree i)))) →
      ∃ M, Feasible (a N).old M ∧ mass w Q ≤ mass w M + 32*τ*opt G w := by
  classical
  let m := 4*τ/W
  let k := 1/τ
  let N := roundCount W τ β
  let g := roundGain W τ β
  have hWr : 0 < (W:ℝ) := by exact_mod_cast hW
  have hm : 0 < m := by dsimp [m]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hmW : m*W/2=2*τ := by dsimp [m]; field_simp; norm_num
  have hg : 0 < g := (round_constants_pos W hW τ β hτ hb).1
  choose T hT using local_progress W hW τ β hτ hτ' hb
  refine ⟨T,?_⟩
  intro n G Q w a degree hbase hchain hQ hdegree hmiss hY hsample
  let ω := opt G w
  let P (i : ℕ) := potential (a i).old (fun e => (w e:ℝ)) m k W (by positivity)
  let V (i : ℕ) := opt (a i).old w
  have hω (i) : (a i).omega=ω := by
    obtain ⟨hG,hw,_⟩ := hbase i
    simp only [omega,ω,hG,hw]
  have hwr (i) : (a i).wr=(fun e => (w e:ℝ)) := by
    funext e; change ((a i).w e:ℝ)=(w e:ℝ); rw [(hbase i).2.1]
  have monoV {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : V i ≤ V j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_refl _
    | succ j _ ih =>
      have hsub := (a j).old_new
      rw [hchain j (by omega)] at hsub
      exact (ih (by omega)).trans (opt_mono w hsub)
  let M := optimumMatching (a N).old (fun e => (w e:ℚ))
  refine ⟨M,(optimumMatching_spec _ _).1,?_⟩
  change mass w Q ≤ V N+32*τ*ω
  by_contra! hfail
  have hcomp : mass w Q ≤ ω := mass_le_opt G Q w
    ⟨fun e he => (mem_filter.mp ((hQ N (le_refl _)).1 he)).1,(hQ N (le_refl _)).2⟩
  have hωp : 0 < ω := by
    have hn := opt_nonneg G w
    change 0 ≤ ω at hn
    have hn' : 0 ≤ V N := opt_nonneg _ _
    linarith only [hcomp,hfail,hn',mul_nonneg hτ.le hn]
  have hstep (i : ℕ) (hi : i < N) : P i + (g/2)*ω ≤ P (i+1) := by
    obtain ⟨hG,hw,hW'⟩ := hbase i
    have hQ' : Feasible (select (a i).G (a i).F (a i).side) Q := by
      rw [hG]; exact hQ i hi.le
    have hm' := hmiss i hi
    have hy' := hY i hi
    rw [← hw] at hm'
    change mass (a i).w Q ≤ mass _ _ + τ*opt G (a i).w at hm'
    rw [← hG] at hm'
    have hgap : opt (a i).old (a i).w+32*τ*(a i).omega ≤ mass (a i).w Q := by
      rw [hw,hω]
      exact (add_le_add (monoV hi.le (le_refl _)) (le_refl _)).trans hfail.le
    have hs := hT (degree i) (a i) hW' (hdegree i hi) Q hQ' hm'
      (by simpa only [hω] using hy') (hsample i hi) hgap
    dsimp only [P]
    simpa only [hwr,hω,hchain i hi] using hs
  have hP₀ : 0 ≤ P 0 := by
    have h := potential_nonneg (a 0) m k hm.le hk.le
    obtain ⟨_,hw,hW'⟩ := hbase 0
    simpa only [P,hwr,hW'] using h
  have hacc (j : ℕ) (hj : j ≤ N) : (j:ℝ)*(g/2*ω) ≤ P j := by
    induction j with
    | zero => simpa using hP₀
    | succ j ih =>
      have h := ih (by omega)
      have hs := hstep j (by omega)
      push_cast
      linarith only [h,hs]
  have hcap : P N ≤ (1+2*τ)*ω := by
    have h := old_cap (a N) m k hm.le
    obtain ⟨_,hw,hW'⟩ := hbase N
    simpa only [P,hwr,hW',hmW,hω] using h
  have hN : 2*(1+2*τ)/g < (N:ℝ) := by
    have hceil := Nat.le_ceil (2*(1+2*τ)/g)
    change 2*(1+2*τ)/g < ((⌈2*(1+2*τ)/g⌉₊+1:ℕ):ℝ)
    push_cast; linarith only [hceil]
  have ha := mul_lt_mul_of_pos_right ((div_lt_iff₀ hg).mp hN) hωp
  linarith only [hacc N (le_refl _),hcap,ha]

end MatchingPTAS.PriceRound
