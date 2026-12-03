import MatchingPTAS.ImprovementSeedTail

/-! # Geometric progress of the randomized bounded-degree local seed -/
noncomputable section
namespace MatchingPTAS.Improvement
open Concentration
variable {n : ℕ}

theorem seedRound_feasible_mono {B M : Finset (Edge n)} (w : Edge n → ℕ) (L : ℕ)
    (hm : Feasible B M) (z : Fin n → Bool) :
    Feasible B (seedRound B M w L z) ∧ value w M ≤ value w (seedRound B M w L z) := by
  simpa using seedRound_gain (P := ∅) w L z hm (Finset.empty_subset _) ∅ (by simp)

/-- An actual local-update round started below the target gains a positive
fraction of the benchmark, except with exponentially small probability.
All constants depend only on the accuracy, integer weight bound, and degree. -/
theorem seed_one_round (a : ℝ) (ha : 0<a) (W d : ℕ) (hW : 0<W) :
    ∃ (L : ℕ) (g c : ℝ), 0 < g ∧ 0 < c ∧
    ∀ (n : ℕ) (B M P : Finset (Edge n)) (w : Edge n → ℕ) (Ω : ℕ),
      (∀ v, (closedNeighborhood B v).card ≤ d+1) → Feasible B M → Feasible B P →
      (∀ e ∈ B, 1 ≤ w e ∧ w e ≤ W) → 0<Ω → value w P ≤ Ω →
      (value w M : ℝ) + a*Ω ≤ value w P →
      productMean (fun _ : Fin n => fairBit) (fun z =>
        if (value w (seedRound B M w L z) : ℝ) < value w M + g*Ω then 1 else 0) ≤
        Real.exp (-c*Ω) := by
  classical
  obtain ⟨l,h,hh,packing⟩ := short_improvement_lemma a ha W hW
  let L := l+1
  let D := L*(d+1)
  let C := D*(d+1)
  let p := (1/2 : ℝ)^D
  let κ := h/(C:ℝ)
  have Lp : 0 < L := Nat.succ_pos _
  have Dp : 0 < D := Nat.mul_pos Lp (Nat.succ_pos _)
  have Cp : 0 < C := Nat.mul_pos Dp (Nat.succ_pos _)
  have pr : 0 < p := by dsimp [p]; positivity
  have kr : 0 < κ := div_pos hh (Nat.cast_pos.mpr Cp)
  refine ⟨L,p*κ/2,p^2*κ/(2*D), by positivity, by positivity,?_⟩
  intro n B M P w Ω degree hm hp weights hΩ bench gap
  obtain ⟨sets,hnum,info,disjoint⟩ := packing n M P w Ω hm.2 hp.2
    (fun e he => weights e ((Finset.union_subset hm.1 hp.1) he)) bench gap
  have nonempty (s) (hs : s ∈ sets) : s.Nonempty := by
    obtain ⟨K,_,v,hclass,_⟩ := (info s hs).2.2
    exact ⟨v,hclass ▸ mem_vertexClass.mpr rfl⟩
  obtain ⟨chosen,hsub,sep,quantity⟩ := pack_improvement_vertices B sets id l d degree disjoint nonempty
    (fun s hs => (info s hs).1.trans (Nat.le_succ _))
  let m := (chosen.card : ℝ)
  have cm : κ * Ω ≤ m := by
    have bound : (sets.card : ℝ) ≤ m*(C:ℝ) := by dsimp [m,C,D,L]; exact_mod_cast quantity
    change (h/(C:ℝ)) * Ω ≤ m
    rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr Cp)]
    exact hnum.trans bound
  have mc : 0 < chosen.card := by
    apply Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos kr (Nat.cast_pos.mpr hΩ)) cm)
  have reads (s) (hs : s ∈ chosen) : (regionReads B s).card ≤ D := calc
    _ ≤ ∑ v ∈ s, (closedNeighborhood B v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ s, (d+1) := Finset.sum_le_sum (fun v _ => degree v)
    _ = s.card*(d+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right (d+1) ((info s (hsub hs)).1.trans (Nat.le_succ _))
  let target (s : Finset (Fin n)) (v : Fin n) := decide (v ∈ s)
  have unon : (chosen.biUnion (regionReads B)).Nonempty := by
    obtain ⟨s,hs⟩ := Finset.card_pos.mp mc
    obtain ⟨v,hv⟩ := nonempty _ (hsub hs)
    exact ⟨v,Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_biUnion.mpr ⟨v,hv,mem_closedNeighborhood.mpr (.inl rfl)⟩⟩⟩
  have tail := isolation_lower chosen (regionReads B) target sep D reads unon
  have hga (z : Fin n → Bool) : (value w M : ℝ) + passCount chosen (regionReads B) target z ≤
      value w (seedRound B M w L z) := by
    have hn := (seedRound_gain w L z hm hp.1 chosen (fun s hs =>
      ⟨(info s (hsub hs)).1.trans (Nat.le_succ _),(info s (hsub hs)).2⟩)).2
    have count : passCount chosen (regionReads B) target z =
        ((chosen.filter (fun s => ∀ v ∈ regionReads B s, z v = decide (v ∈ s))).card : ℝ) := by
      unfold passCount indicator target; simp
    rw [count]; exact_mod_cast hn
  change _ ≤ Real.exp (- (p^2*κ/(2*(D:ℝ))) * Ω)
  apply (product_mono (fun _ : Fin n => fairBit) (fun z => show
      (if (value w (seedRound B M w L z) : ℝ) < value w M + p*κ/2*Ω then (1:ℝ) else 0) ≤
      (if passCount chosen (regionReads B) target z ≤ p*m/2 then 1 else 0) by
        split_ifs <;> nlinarith [hga z, mul_le_mul_of_nonneg_left cm pr.le])).trans (tail.trans ?_)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_mul, neg_le_neg_iff]
  calc
    _ = p^2*(κ*Ω)/(2*(D:ℝ)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cm (sq_nonneg _)) (by positivity)

end MatchingPTAS.Improvement
