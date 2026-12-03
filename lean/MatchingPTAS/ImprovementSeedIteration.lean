import MatchingPTAS.ImprovementSeed

/-! # The bounded number of actual randomized local seed rounds -/
noncomputable section
namespace MatchingPTAS.Improvement
open Concentration
variable {n : ℕ}

/-- The algorithm's matching on a supplied tape of independent vertex colorings. -/
def seedOutput (B : Finset (Edge n)) (w : Edge n → ℕ) (L : ℕ) (M : Finset (Edge n)) :
    List (Fin n → Bool) → Finset (Edge n)
  | [] => M
  | z :: zs => seedOutput B w L (seedRound B M w L z) zs

/-- Independent fresh fair vertex bits in each of the t successive rounds. -/
def tapeMean : ℕ → (List (Fin n → Bool) → ℝ) → ℝ
  | 0, f => f []
  | t+1, f => productMean (fun _ : Fin n => fairBit) (fun z => tapeMean t (fun zs => f (z :: zs)))

theorem output_feasible_mono (B : Finset (Edge n)) (w : Edge n → ℕ) (L : ℕ)
    (M : Finset (Edge n)) (hm : Feasible B M) (zs : List (Fin n → Bool)) :
    Feasible B (seedOutput B w L M zs) ∧ value w M ≤ value w (seedOutput B w L M zs) := by
  induction zs generalizing M with
  | nil => exact ⟨hm, le_rfl⟩
  | cons z zs ih =>
    obtain ⟨fe,inc⟩ := seedRound_feasible_mono w L hm z
    obtain ⟨fe',inc'⟩ := ih _ fe
    exact ⟨fe',inc.trans inc'⟩

theorem fair_const (n : ℕ) (c : ℝ) : productMean (fun _ : Fin n => fairBit) (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change oneMean fairBit (fun _ => productMean _ (fun _ => c)) = c
    simp only [ih,oneMean,Fintype.sum_bool,fairBit_mass]; ring

theorem tape_const (c : ℝ) (t : ℕ) : tapeMean (n:=n) t (fun _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [tapeMean,ih,fair_const]

theorem tape_mono (t : ℕ) (f h : List (Fin n → Bool) → ℝ) (le : ∀ zs, f zs ≤ h zs) :
    tapeMean t f ≤ tapeMean t h := by
  induction t generalizing f h with
  | zero => exact le []
  | succ t ih => exact product_mono _ (fun z => ih _ _ (fun zs => le (z::zs)))

/-- Independent repetitions act on the current random matching. The success
probability on each active round is applied conditional on its entire history.
-/
theorem iterate_progress (B P : Finset (Edge n)) (w : Edge n → ℕ) (Ω L : ℕ)
    (a g δ : ℝ) (hδ : 0 ≤ δ)
    (step : ∀ M, Feasible B M → (value w M : ℝ) + a*Ω < value w P →
       productMean (fun _ : Fin n => fairBit) (fun z =>
        if (value w (seedRound B M w L z) : ℝ) < value w M + g*Ω then 1 else 0) ≤ δ)
    (t : ℕ) (M : Finset (Edge n)) (hm : Feasible B M)
    (budget : (value w P : ℝ) ≤ value w M + t*(g*Ω) + a*Ω) :
    tapeMean t (fun zs => if (value w (seedOutput B w L M zs) : ℝ) + a*Ω < value w P then 1 else 0)
      ≤ t*δ := by
  induction t generalizing M with
  | zero =>
    change (if (value w M : ℝ) + a*Ω < value w P then 1 else 0) ≤ (0:ℕ)*δ
    simp only [Nat.cast_zero,zero_mul,add_zero] at budget ⊢
    rw [if_neg (not_lt.mpr budget)]
  | succ t ih =>
    by_cases reached : (value w P : ℝ) ≤ value w M + a*Ω
    · have nofail (zs : List (Fin n → Bool)) :
          ¬(value w (seedOutput B w L M zs) : ℝ) + a*Ω < value w P := by
        have monotone : (value w M:ℝ) ≤ value w (seedOutput B w L M zs) := by
          exact_mod_cast (output_feasible_mono B w L M hm zs).2
        linarith
      simp only [nofail,if_false,tape_const]
      positivity
    · push Not at reached
      let μ := fun _ : Fin n => fairBit
      let bad (z : Fin n → Bool) : ℝ :=
        if (value w (seedRound B M w L z) : ℝ) < value w M + g*Ω then 1 else 0
      have cond (z : Fin n → Bool) : tapeMean t (fun zs =>
          if (value w (seedOutput B w L (seedRound B M w L z) zs) : ℝ) +a*Ω < value w P then 1 else 0)
          ≤ t*δ + bad z := by
        by_cases failure : (value w (seedRound B M w L z) : ℝ) < value w M + g*Ω
        · have upper := (tape_mono t (fun zs =>
                if (value w (seedOutput B w L (seedRound B M w L z) zs) : ℝ) +a*Ω < value w P
                then 1 else 0) (fun _ => 1) (fun zs => by split <;> norm_num)).trans (tape_const 1 t).le
          simp only [bad,failure,if_true]
          linarith [mul_nonneg (Nat.cast_nonneg t) hδ]
        · push Not at failure
          have sub : (value w P : ℝ) ≤ value w (seedRound B M w L z) + t*(g*Ω) + a*Ω := by
            push_cast at budget; nlinarith
          have h := ih (seedRound B M w L z) (seedRound_feasible_mono w L hm z).1 sub
          simpa [bad,not_lt_of_ge failure] using h
      calc
        _ ≤ productMean μ (fun z => t*δ + bad z) := product_mono μ cond
        _ = t*δ + productMean μ bad := by rw [product_add,fair_const]
        _ ≤ t*δ + δ := add_le_add_right (step M hm reached) _
        _ = (t+1:ℕ)*δ := by push_cast; ring

/-- Starting empty, a constant number of bounded-degree local rounds attains
the optimum comparison weight up to additive a·Ω, with failure at most
T·exp(−cΩ). The probability is that of the actual output matching. -/
theorem local_seed (a : ℝ) (ha : 0<a) (W d : ℕ) (hW : 0<W) :
    ∃ (L T : ℕ) (c : ℝ), 0<c ∧
    ∀ (n : ℕ) (B P : Finset (Edge n)) (w : Edge n → ℕ) (Ω : ℕ),
      (∀ v, (closedNeighborhood B v).card ≤ d+1) → Feasible B P →
      (∀ e ∈ B, 1 ≤ w e ∧ w e ≤ W) → 0<Ω → value w P ≤ Ω →
      tapeMean T (fun zs => if (value w (seedOutput B w L ∅ zs) : ℝ)+a*Ω < value w P then 1 else 0)
        ≤ T * Real.exp (-c*Ω) := by
  obtain ⟨L,g,c,hg,hc,step⟩ := seed_one_round a ha W d hW
  obtain ⟨T,hT⟩ := exists_nat_gt (1/g)
  have hTg : 1 ≤ (T:ℝ)*g := (div_le_iff₀ hg).mp hT.le
  refine ⟨L,T,c,hc,?_⟩
  intro n B P w Ω degree hp weights pos bench
  apply iterate_progress B P w Ω L a g _ (Real.exp_pos _).le
      (fun M hm hgap => step n B M P w Ω degree hm hp weights pos bench hgap.le)
      T ∅ ⟨Finset.empty_subset _,isMatching_empty⟩
  have b : (value w P : ℝ) ≤ Ω := by exact_mod_cast bench
  have prod := mul_le_mul_of_nonneg_right hTg (Nat.cast_nonneg Ω)
  have aa := mul_nonneg ha.le (Nat.cast_nonneg Ω)
  rw [show value w ∅ = 0 from Finset.sum_empty]; simp only [Nat.cast_zero,zero_add]
  nlinarith

end MatchingPTAS.Improvement
