import MatchingPTAS.ImprovementTheorem

/-! The local-search stopping rule used in Algorithm 1 and Section 6.
Any sequence of improving short alternating-path or even-cycle flips
can be used: only the absence of a further flip enters this conclusion. -/
namespace MatchingPTAS.Improvement
open Finset

theorem short_augmentation_stopping_rule (η : ℝ) (positive : 0<η) (W : ℕ) (unit : 0<W) :
    ∃L : ℕ,∀ {n : ℕ} (B : Finset (Edge n)) (w : Edge n → ℕ),
      (∀e∈B,1≤w e ∧ w e≤W) →
      ∀M : Finset (Edge n),Feasible B M →
      (∀P : Finset (Edge n),Feasible B P → ∀s : Finset (Fin n),s.card≤L → ¬OrderedGain M P w s) →
      ∀P : Finset (Edge n),Feasible B P → (1-η)*(value w P:ℝ) ≤ (value w M:ℝ) := by
  obtain ⟨L,c,pos,many⟩:=short_improvement_lemma η positive W unit
  refine ⟨L,?_⟩
  intro n B w weights M feasible stopped P comp
  by_contra! gap
  have opt : 0<(value w P:ℝ):=by
    by_contra! h
    have zero : (value w P:ℝ)=0:=le_antisymm h (Nat.cast_nonneg _)
    rw [zero,mul_zero] at gap
    exact (Nat.cast_nonneg _) |>.not_gt gap
  have close : (value w M:ℝ)+η*value w P≤value w P:=by linarith only [gap]
  obtain ⟨sets,count,legal,_⟩:=many n M P w (value w P) feasible.2 comp.2
    (fun e he=>weights e ((Finset.union_subset feasible.1 comp.1) he)) le_rfl close
  have nonempty : sets.Nonempty:=by
    by_contra! empty
    simp [empty] at count
    exact (mul_pos pos opt).not_ge count
  obtain ⟨s,hs⟩:=nonempty
  exact stopped P comp s (legal s hs).1 (legal s hs).2.2

end MatchingPTAS.Improvement
