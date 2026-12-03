import MatchingPTAS.OuterCutWitness
import MatchingPTAS.OuterCutProgress

/-! Conditional outer progress and the terminal sparse-subgraph guarantee
for general graphs. -/
namespace MatchingPTAS.OuterCut
open Finset Improvement Concentration PriceRound
open scoped Classical
variable {n : ℕ}

/-- On the intersection of the physical seed, cut and inner success events,
a deficient outer round raises the actual optimum. -/
theorem progress_on_success {G H H' M P : Finset (Edge n)} {w : Edge n → ℕ} {χ : Fin n → Bool}
    (κ : ℝ) (hk : 0 ≤ κ) (hm : Feasible H M) (grow : H ⊆ H')
    (seed : opt H w ≤ mass w M+(κ/4)*mass w P)
    (win : Witness G H M P w χ (κ*mass w P))
    (inner : Inner G H H' M P w χ ((κ/8)*mass w P)) :
    opt H w + (κ/2)*mass w P ≤ opt H' w := by
  obtain ⟨Q,hq,source,hgain⟩ := win
  obtain ⟨R,hf,_,hr⟩ := outer_progress w χ hm grow Q hq source _ _ _ seed hgain inner
  have hp : 0 ≤ mass w P := by unfold mass; positivity
  linarith only [hr,mass_le_opt H' R w hf,mul_nonneg hk hp]

/-- Conditional on the fixed graph, seed, any earlier history, and all
auxiliary randomness other than these fresh colors, a bad outer gain on
the inner-success event has exponentially small probability. The stored
subgraph may depend on the colors, so there is no conditioning on successful
inner calls after seeing the colors. -/
theorem outer_failure_bound (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 0 < W) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ {n : ℕ} (G H M P : Finset (Edge n)) (w : Edge n → ℕ)
      (next : (Fin n → Bool) → Finset (Edge n)),
      Feasible H M → H ⊆ G → Feasible G P →
      (∀ e ∈ G, 1 ≤ w e ∧ w e ≤ W) →
      (∀ χ, H ⊆ next χ) → 0 < mass w P →
      opt H w+ε*mass w P ≤ mass w P →
      opt H w ≤ mass w M+(κ/4)*mass w P →
      productMean (fun _ => fair) (fun χ => if
        Inner G H (next χ) M P w χ ((κ/8)*mass w P) ∧
        opt (next χ) w < opt H w+(κ/2)*mass w P then (1:ℝ) else 0)
        ≤ Real.exp (-c*mass w P) := by
  obtain ⟨κ,c,hk,hc,cut⟩ := color_witness ε hε W hW
  refine ⟨κ,c,hk,hc,?_⟩
  intro n G H M P w next hm hH hP weights grow hpos hdef seed
  have hgap := (add_le_add (mass_le_opt H M w hm) (le_refl _)).trans hdef
  apply le_trans _ (cut G H M P w hm hH hP weights hpos hgap)
  apply product_mono
  intro χ
  split_ifs with bad win win
  · exact False.elim ((not_lt_of_ge (progress_on_success κ hk.le hm (grow χ) seed win bad.1)) bad.2)
  all_goals norm_num

noncomputable def outerRounds (κ : ℝ) : ℕ := ⌈2/κ⌉₊+1

/-- A deterministic terminal assertion on the realized success events.
The edge count sums the actual round budgets. In particular, rank-linear
budgets continue to give a rank-linear final edge count. -/
theorem terminal_sparse {n : ℕ} (G P : Finset (Edge n)) (w : Edge n → ℕ) (ε κ : ℝ)
    (_hε : 0 ≤ ε) (hk : 0 < κ) (_hp : Feasible G P) (hopt : mass w P=opt G w)
    (H M : ℕ → Finset (Edge n)) (χ : ℕ → Fin n → Bool) (budget : ℕ → ℕ)
    (hbase : H 0 = ∅) (hG : ∀ i, H i ⊆ G)
    (grow : ∀ i < outerRounds κ, H i ⊆ H (i+1))
    (space : ∀ i < outerRounds κ, (H (i+1)).card ≤ (H i).card+budget i)
    (seed : ∀ i < outerRounds κ, Feasible (H i) (M i) ∧
      opt (H i) w ≤ mass w (M i)+(κ/4)*mass w P)
    (colors : ∀ i < outerRounds κ, opt (H i) w < (1-ε)*mass w P →
      Witness G (H i) (M i) P w (χ i) (κ*mass w P))
    (inner : ∀ i < outerRounds κ, Inner G (H i) (H (i+1)) (M i) P w (χ i) ((κ/8)*mass w P)) :
    (H (outerRounds κ)).card ≤ ∑ i ∈ range (outerRounds κ), budget i ∧
    ∃ R, Feasible (H (outerRounds κ)) R ∧ R ⊆ G ∧ (1-ε)*opt G w ≤ mass w R := by
  let N := outerRounds κ
  let ω := mass w P
  let V (i : ℕ) := opt (H i) w
  have nonneg (i) : 0 ≤ V i := by dsimp [V,opt,mass]; positivity
  have hb : 0 ≤ ω := by dsimp [ω,mass]; positivity
  have card (i) (hi : i ≤ N) : (H i).card ≤ ∑ j ∈ range i, budget j := by
    induction i with
    | zero => simp [hbase]
    | succ i ih =>
      rw [sum_range_succ]; exact (space i (by omega)).trans (Nat.add_le_add_right (ih (by omega)) _)
  refine ⟨card N (le_refl _),?_⟩
  let R := optimumMatching (H N) (fun e => (w e:ℚ))
  have hR : Feasible (H N) R := (optimumMatching_spec _ _).1
  refine ⟨R,hR,hR.1.trans (hG _),?_⟩
  rw [← hopt]
  change (1-ε)*ω ≤ V N
  by_contra! hnear
  have hωp : 0 < ω := by
    rcases eq_or_lt_of_le hb with h|h
    · rw [← h,mul_zero] at hnear; exact False.elim ((not_lt_of_ge (nonneg N)) hnear)
    · exact h
  have mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : H i ⊆ H j := by
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => exact (ih (by omega)).trans (grow j (by omega))
  have massMono {i} (hi : i ≤ N) : V i ≤ V N := by
    have h := (optimumMatching_spec (H i) (fun e => (w e:ℚ))).1
    exact mass_le_opt _ _ _ ⟨h.1.trans (mono hi (le_refl _)),h.2⟩
  have growV (i) (hi : i < N) : V i + κ/2*ω ≤ V (i+1) := by
    obtain ⟨hm,hs⟩ := seed i hi
    exact progress_on_success κ hk.le hm (grow i hi) hs
      (colors i hi ((massMono hi.le).trans_lt hnear)) (inner i hi)
  have acc (i) (hi : i ≤ N) : (i:ℝ)*(κ/2*ω) ≤ V i := by
    induction i with
    | zero => simpa using nonneg 0
    | succ i ih =>
      have h := ih (by omega); have h' := growV i (by omega)
      push_cast; linarith only [h,h']
  have hn : 2/κ < (N:ℝ) := by
    have h := Nat.le_ceil (2/κ)
    change 2/κ < ((⌈2/κ⌉₊+1:ℕ):ℝ); push_cast; linarith only [h]
  have upper : V N ≤ ω := by
    rw [show ω=opt G w from hopt]
    exact mass_le_opt _ R w ⟨hR.1.trans (hG _),hR.2⟩
  linarith only [acc N (le_refl _),upper,mul_lt_mul_of_pos_right ((div_lt_iff₀ hk).mp hn) hωp]

end MatchingPTAS.OuterCut
