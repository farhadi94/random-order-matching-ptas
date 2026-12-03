import MatchingPTAS.PatternObserved

/-! The signed estimator as a function only of the original edges seen in the
two intervals. This identity couples the implemented estimate to the
physical-coordinate tail bound. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
variable {n m : ℕ}

def stageReference (H : Finset (Edge n)) (code : Edge n ↪ Fin m) (z : Fin m → Option Bool) :=
  H.filter (fun e => z (code e)=some true)

def stageCandidate (J : Finset (Edge n)) (code : Edge n ↪ Fin m) (z : Fin m → Option Bool) :=
  J.filter (fun e => z (code e)=some false)

def observedNeighborEstimate (T A : Finset (Edge n)) (v : Fin n) (R K : ℕ)
    (f : Fin n → Finset (Edge n) → ℚ) (a b : ℚ) : ℚ :=
  neighborSum T A v R (fun w U => (∑ Q ∈ smallSupports U K, coeff (f w) Q/a^Q.card)/b)

theorem estimate_on_observations (H J : Finset (Edge n)) (v : Fin n) (R K : ℕ)
    (code : Edge n ↪ Fin m) (z : Fin m → Option Bool) (a b : ℚ)
    (f : Fin n → Finset (Edge n) → ℚ) (loc : ∀ w T, f w (view T w R)=f w T) :
    let weight (i : NeighborTerm H J v R K) :=
      coeff (f (opposite i.val.1 v)) i.val.2 / (a^(tagSupport code i).card*b)
    termSum weight (tagSupport code) (tagCandidate code) z =
      observedNeighborEstimate (stageReference H code z) (stageCandidate J code z) v R K f a b := by
  classical
  intro weight
  let T := stageReference H code z
  let A := stageCandidate J code z
  let g := fun (q : Edge n × Finset (Edge n)) =>
    (coeff (f (opposite q.1 v)) q.2/(a^q.2.card*b)) *
    (if Sampling.observed (q.2.map code) {code q.1} z then (1:ℚ) else 0)
  have normalize (i : NeighborTerm H J v R K) :
      weight i * (if Sampling.observed (tagSupport code i) {tagCandidate code i} z then (1:ℚ) else 0) = g i.val := by
    by_cases hits : Sampling.observed (i.val.2.map code) {code i.val.1} z <;>
      simp [weight,tagSupport,tagCandidate,g,hits]
  unfold termSum
  simp_rw [normalize]
  rw [Finset.sum_coe_sort,tagged_sum]
  have incl : incident A v = (incident J v).filter (fun e => z (code e)=some false) := by
    ext e
    simp [A,incident,stageCandidate,and_assoc,and_left_comm,and_comm]
  change _ = ∑ e ∈ incident A v, (∑ Q ∈ smallSupports (view T (opposite e v) R) K,
    coeff (f (opposite e v)) Q/a^Q.card)/b
  rw [incl,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  have supports {Q} (hQ : Q ∈ smallSupports (view H (opposite e v) R) K) : Q ⊆ H :=
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1).trans (Finset.filter_subset _ _)
  by_cases he : z (code e) = some false
  · rw [if_pos he, observed_expansion (H:=H) (T:=T) (Finset.filter_subset _ _) (opposite e v) R K (f (opposite e v)) (loc _) a, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro Q hQ
    have crit : Sampling.observed (Q.map code) {code e} z ↔ Q ⊆ T := by
      constructor
      · intro h i hi
        exact Finset.mem_filter.mpr ⟨supports hQ hi,h.1 _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩)⟩
      · intro h
        constructor
        · intro i hi
          obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
          exact (Finset.mem_filter.mp (h hj)).2
        · simpa using he
    by_cases h : Q ⊆ T <;> simp [g,crit,h,div_div]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro Q _
    have h : ¬ Sampling.observed (Q.map code) {code e} z := fun h => he (h.2 _ (by simp))
    simp [g,h]

end MatchingPTAS.Concentration
