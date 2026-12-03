import MatchingPTAS.OuterCut
import MatchingPTAS.ImprovementSeedIteration

/-! Joint outer-round bound for the actual local seed and an independent
fresh random cut, allowing the new stored graph to depend on both draws. -/
namespace MatchingPTAS.OuterCut
open Finset Improvement Concentration PriceRound
open scoped Classical
variable {n : ℕ}

private theorem tape_add (T : ℕ) (f h : List (Fin n → Bool) → ℝ) :
    tapeMean T (fun z => f z+h z)=tapeMean T f+tapeMean T h := by
  induction T generalizing f h with
  | zero => rfl
  | succ T ih =>
    simp only [tapeMean]
    simp_rw [ih (fun z => f (_::z)) (fun z => h (_::z))]
    rw [product_add]

private theorem cast_value (w : Edge n → ℕ) (M : Finset (Edge n)) : (value w M:ℝ)=mass w M := by
  simp [value,mass]

/-- The seed tolerance and the gain κ are fixed before the core degree d.
The only deterministic approximation assumption is the loss from deleting
vertices to create the core B. For each fixed core this controls the joint
bad event under the actual finite random tape followed by fair coloring. -/
theorem seed_cut_failure_bound (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 0 < W) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ d : ℕ, ∃ L T : ℕ, ∃ b : ℝ, 0 < b ∧
    ∀ {n : ℕ} (G H B P : Finset (Edge n)) (w : Edge n → ℕ)
      (next : List (Fin n → Bool) → (Fin n → Bool) → Finset (Edge n)),
      B ⊆ H → H ⊆ G → Feasible G P → mass w P=opt G w →
      (∀ e ∈ G, 1 ≤ w e ∧ w e ≤ W) → (∀ v, (closedNeighborhood B v).card ≤ d+1) →
      (∀ zs χ, H ⊆ next zs χ) → 0 < mass w P →
      opt H w+ε*mass w P ≤ mass w P → opt H w ≤ opt B w+(κ/8)*mass w P →
      tapeMean T (fun zs => productMean (fun _ => fair) (fun χ =>
        if Inner G H (next zs χ) (seedOutput B w L ∅ zs) P w χ ((κ/8)*mass w P) ∧
          opt (next zs χ) w < opt H w+(κ/2)*mass w P then (1:ℝ) else 0))
          ≤ T*Real.exp (-b*mass w P) + Real.exp (-c*mass w P) := by
  obtain ⟨κ,c,hκ,hc,cut⟩ := outer_failure_bound ε hε W hW
  refine ⟨κ,c,hκ,hc,?_⟩
  intro d
  obtain ⟨L,T,b,hb,seed⟩ := local_seed (κ/8) (by positivity) W d hW
  refine ⟨L,T,b,hb,?_⟩
  intro n G H B P w next hB hH hP hopt weights degree grow hpos hdef core
  let A := optimumMatching B (fun e => (w e:ℚ))
  let M (zs) := seedOutput B w L ∅ zs
  let seedBad (zs : List (Fin n → Bool)) : ℝ :=
    if (value w (M zs):ℝ) + (κ/8)*(value w P:ℝ) < (value w A:ℝ) then 1 else 0
  have hA : Feasible B A := (optimumMatching_spec B _).1
  have hAval : mass w A=opt B w := rfl
  have hpNat : 0 < value w P := by
    have hh : 0 < (value w P:ℝ) := by rwa [cast_value]
    exact_mod_cast hh
  have hbNat : value w A ≤ value w P := by
    have hR : mass w A ≤ mass w P := by
      rw [hopt]; exact mass_le_opt G A w ⟨hA.1.trans (hB.trans hH),hA.2⟩
    rw [← cast_value,← cast_value] at hR
    exact_mod_cast hR
  have hsb : tapeMean T seedBad ≤ (T:ℝ)*Real.exp (-b*mass w P) := by
    simpa only [seedBad,M,cast_value] using seed n B A w (value w P) degree hA
      (fun e he => weights e (hH (hB he))) hpNat hbNat
  let fail (zs : List (Fin n → Bool)) (χ : Fin n → Bool) : ℝ :=
    if Inner G H (next zs χ) (M zs) P w χ ((κ/8)*mass w P) ∧
      opt (next zs χ) w < opt H w+(κ/2)*mass w P then 1 else 0
  let err := Real.exp (-c*mass w P)
  have point (zs) : productMean (fun _ => fair) (fail zs) ≤ seedBad zs+err := by
    by_cases bad : (value w (M zs):ℝ)+(κ/8)*(value w P:ℝ) < (value w A:ℝ)
    · have h1 : productMean (fun _ => fair) (fail zs) ≤ 1 := by
        rw [← fair_const n 1]
        apply product_mono
        intro χ; dsimp only [fail]; split <;> norm_num
      rw [show seedBad zs=1 from if_pos bad]
      exact h1.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have hgood := le_of_not_gt bad
      simp only [cast_value,hAval] at hgood
      have hm' := (output_feasible_mono B w L ∅ ⟨empty_subset _,isMatching_empty⟩ zs).1
      have hm : Feasible H (M zs) := ⟨hm'.1.trans hB,hm'.2⟩
      have hmass : opt H w ≤ mass w (M zs)+(κ/4)*mass w P := by linarith only [core,hgood]
      rw [show seedBad zs=0 from if_neg bad,zero_add]
      exact cut G H (M zs) P w (next zs) hm hH hP weights (grow zs) hpos hdef hmass
  change tapeMean T (fun zs => productMean (fun _ => fair) (fail zs)) ≤ _
  have bound := tape_mono T _ _ point
  rw [tape_add, tape_const] at bound
  exact bound.trans (add_le_add hsb (le_refl err))

end MatchingPTAS.OuterCut
