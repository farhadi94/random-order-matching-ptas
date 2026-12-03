import MatchingPTAS.EligibilityStage
import MatchingPTAS.ObservedCrop

/-! The algorithm evaluates every original candidate and reference edge
available in its intervals. The degree cutoffs below affect only the
analysis. The coupling charges the weight of their deterministic exceptions. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns

theorem full_stage_confidence (P : Polynomial ℚ) (r K j h : ℕ) {A : ℚ} (hA : 0<A)
    {E c : ℝ} (hE : 0<E) (hc : 0<c) :
    ∃ (D M N₀ : ℕ) (b : ℝ) (s : ℕ), 8≤M ∧ 0<b ∧
      ∀ {n m N ℓ : ℕ} (rank : ℝ), N₀≤N → 0<ℓ → b*(1+ℓ)^s≤rank →
      let t := dyadicCutoff M N
      let q := 1/(t:ℚ)
      ∀ (H J : Finset (Edge n)) (_ : Disjoint H J) (_ : ((H∪J).card:ℝ)≤E*rank*N)
        (Y : Finset (Fin n)) (_ : ∀ v,(incident (crop J Y) v).card≤N)
        (_ : ∀ v,(neighbors (crop J Y) v).card≤N)
        (code : Edge n ↪ Fin m) (rule : Fin n → Finset (Edge n) → ℚ) (_ : ∀ v Q, |rule v Q|≤1)
        (w : Fin n → ℝ) (_ : ∀ v,0≤w v ∧ w v≤c*(1+ℓ)^h) (_ : ∑ v,(w v-1)^2≤E*rank),
        ∃ (hn : 0≤q) (hab : q+q≤1),
          let S := cropExceptions H J (highVertices H t) Y (r+2)
          let f := rootedSquare P r K rule
          productMean (fun _ : Fin m => phaseLaw q q hn hn hab)
            (fun z => if rank/(N:ℝ)^j + ∑ v∈S,w v ≤
              eventWeight w (observedError H J code (r+2) D f q q ((N:ℚ)/(A*t))) z then 1 else 0)
            ≤ (1+2*n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨D,M,N₀,b,s,h8,hb,good⟩ := eligibility_stage_confidence P r K j h hA hE hc
  refine ⟨D,M,max N₀ ((2^M)^6),b,s,h8,hb,?_⟩
  intro n m N ℓ rank start hl gate t q H J hj size Y capJ nbrJ code rule binary w hw sq
  let X := highVertices H t
  let H₀ := crop H X
  let J₀ := crop J Y
  let f := rootedSquare P r K rule
  let u := (N:ℚ)/(A*t)
  have loc := rootedSquare_local P r K rule
  have capH (v) : (incident H₀ v).card≤t := by
    dsimp only [H₀,X]; rw [crop_eq_trim]; exact trim_degree H t v
  have hd : Disjoint H₀ J₀ := hj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cards : ((H₀∪J₀).card:ℝ)≤E*rank*N :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)))).trans size
  have lb : (2^M)^6≤N := (le_max_right _ _).trans start
  have npos : 0<N := (Nat.pow_pos (Nat.pow_pos (by decide)) (n:=6)).trans_le lb
  by_cases hne : 0<(H₀∪J₀).card
  · obtain ⟨hn,hab,tail⟩ := good rank ((le_max_left _ _).trans start) hl gate H₀ J₀ hd hne cards capH capJ nbrJ code rule binary w hw sq
    refine ⟨hn,hab,?_⟩
    exact (crop_error_tail H J X Y code (r+2) D f loc q q u w (fun v => (hw v).1) _ _).trans tail
  · have tsix : 6≤t := dyadic_cutoff_large (by omega) lb
    have tq : (2:ℚ)≤t := by exact_mod_cast (show 2≤t by omega)
    have tp : (0:ℚ)<t := by linarith
    have hn : 0≤q := by dsimp [q]; positivity
    have hab : q+q≤1 := by dsimp [q]; rw [← add_div,div_le_one tp]; linarith
    refine ⟨hn,hab,?_⟩
    apply (crop_error_tail H J X Y code (r+2) D f loc q q u w (fun v => (hw v).1) _ _).trans
    have nil : J₀=∅ := Finset.card_eq_zero.mp (by
      have le := Finset.card_le_card (Finset.subset_union_right (s₁:=H₀) (s₂:=J₀))
      omega)
    have up : 0<u := by dsimp [u]; positivity
    have rp : 0<rank := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^s) gate
    have xp : 0<rank/(N:ℝ)^j := by positivity
    have none (v z) : observedError H₀ J₀ code (r+2) D f q q u v z=false := by
      simp [observedError,nil,observedNeighborEstimate,neighborSum,stageCandidate,incident,not_le.mpr up]
    change productMean _ (fun z => if rank/(N:ℝ)^j≤eventWeight w (observedError H₀ J₀ code (r+2) D f q q u) z then 1 else 0) ≤ _
    simp [eventWeight,none,not_le.mpr xp,productMean_explicit]
    positivity

end MatchingPTAS.Concentration
