import MatchingPTAS.PatternRank
import MatchingPTAS.PatternTruncation

/-! The nonnegative surrogate for a rooted local rule. Substituting a polynomial
in the degrees of the incident vertices and squaring gives uniformly bounded
rank in the original physical edge labels. -/
namespace MatchingPTAS.LocalPatterns
variable {n : ℕ}

noncomputable def rawScore (P : Polynomial ℚ) (f : Finset (Edge n) → ℚ) (K : ℕ)
    (S : Finset (Edge n)) : ℚ :=
  ∑ Q ∈ S.powerset.filter (fun Q => Q.card ≤ K),
    coeff f Q * ∏ w ∈ coveredVertices Q, P.eval ((incident S w).card : ℚ)

private theorem degree_on_subsets (H S : Finset (Edge n)) (hS : S ⊆ H) (w : Fin n) :
    selectedDegree (incident H w).toList S = (incident S w).card := by
  classical
  unfold selectedDegree
  rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  congr 1
  ext e
  simp only [List.mem_toFinset,List.mem_filter,Finset.mem_toList,decide_eq_true_eq,incident,Finset.mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hS h.1,h.2⟩,h.1⟩⟩

/-- Expand once on an ambient graph. For each observed subgraph the monomial
checks that every physical edge of a support has appeared. -/
theorem raw_on_ambient (P : Polynomial ℚ) (f : Finset (Edge n) → ℚ) (K : ℕ)
    {S H : Finset (Edge n)} (hS : S ⊆ H) :
    rawScore P f K S = ∑ Q ∈ H.powerset.filter (fun Q => Q.card ≤ K),
      (coeff f Q * monomial Q S) * ∏ w ∈ coveredVertices Q, P.eval ((incident S w).card : ℚ) := by
  unfold rawScore
  calc
    _ = ∑ Q ∈ S.powerset.filter (fun Q => Q.card ≤ K),
          (coeff f Q * monomial Q S) * ∏ w ∈ coveredVertices Q, P.eval ((incident S w).card : ℚ) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      simp [monomial,Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1]
    _ = _ := by
      apply Finset.sum_subset
      · intro Q hQ
        obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hQ
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hq).trans hS),hk⟩
      · intro Q hQ h
        have hn : ¬Q ⊆ S := fun sub => h (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr sub,(Finset.mem_filter.mp hQ).2⟩)
        simp [monomial,hn]

theorem rawScore_rank (P : Polynomial ℚ) (K : ℕ) :
    ∃ D : ℕ, ∀ {n : ℕ} (H : Finset (Edge n)) (f : Finset (Edge n) → ℚ), HasRankOn H (rawScore P f K) D := by
  obtain ⟨k,hk⟩ := polynomial_in_degree P
  refine ⟨K+2*K*k, fun {n} H f => ?_⟩
  let factors := fun (w : Fin n) (S : Finset (Edge n)) => P.eval ((incident S w).card : ℚ)
  have vertex (w) : HasRankOn H (factors w) k := by
    obtain ⟨p,hp,hr⟩ := hk (incident H w).toList
    exact ⟨p,fun S h => by rw [hp,degree_on_subsets _ _ h],hr⟩
  have each (Q : Finset (Edge n)) (small : Q.card ≤ K) :
      HasRankOn H (fun S => (coeff f Q*monomial Q S)*∏ w ∈ coveredVertices Q, factors w S) (K+2*K*k) :=
    ((HasRankOn.term H Q (coeff f Q)).mul (HasRankOn.prod _ _ k (fun w _ => vertex w))).mono
      (Nat.add_le_add small (Nat.mul_le_mul_right _ ((card_coveredVertices_le _).trans (Nat.mul_le_mul_left _ small))))
  obtain ⟨p,hp,hr⟩ := HasRankOn.sum (H:=H) (H.powerset.filter (fun Q => Q.card ≤ K))
    (fun Q S => (coeff f Q*monomial Q S)*∏ w ∈ coveredVertices Q, factors w S) _
    (fun Q h => each Q (Finset.mem_filter.mp h).2)
  exact ⟨p, fun S h => (hp S h).trans (raw_on_ambient P f K h).symm,hr⟩

theorem squaredScore_rank (P : Polynomial ℚ) (K : ℕ) :
    ∃ D : ℕ, ∀ {n : ℕ} (H : Finset (Edge n)) (f : Finset (Edge n) → ℚ),
      HasRankOn H (fun S => rawScore P f K S ^ 2) D := by
  obtain ⟨d,hd⟩ := rawScore_rank P K
  exact ⟨d+d,fun {_} H f => by simpa only [pow_two] using (hd H f).mul (hd H f)⟩

end MatchingPTAS.LocalPatterns
