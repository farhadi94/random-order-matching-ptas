import MatchingPTAS.LocalSupport

/-! Bound the number of large or exceptional rooted neighborhoods after endpoint
deletion. Charge a root to a vertex of largest original degree in its ball.
Restricting to vertices with degree at most that value bounds both the size of
the ball and the number of roots that can charge the same vertex. -/
namespace MatchingPTAS.LocalPatterns

variable {n : ℕ}

theorem root_in_ball (H : Finset (Edge n)) (v : Fin n) (r : ℕ) : v ∈ ball H v r :=
  ball_grows H v (Nat.zero_le r) (by simp [ball])

private theorem prepend_step {H : Finset (Edge n)} {x y : Fin n} (h : step H x y)
    (r : ℕ) : ball H y r ⊆ ball H x (r+1) := by
  induction r with
  | zero =>
    intro w hw
    have : w = y := by simpa [ball] using hw
    subst w
    exact (mem_ball_succ _ _ _ _).mpr (Or.inr ⟨x,root_in_ball H x 0,h⟩)
  | succ r ih =>
    intro w hw
    rw [mem_ball_succ] at hw ⊢
    rcases hw with hw | ⟨z,hz,hs⟩
    · exact Or.inl (ih hw)
    · exact Or.inr ⟨z,ih hz,hs⟩

theorem ball_symm {H : Finset (Edge n)} {v w : Fin n} (r : ℕ)
    (h : w ∈ ball H v r) : v ∈ ball H w r := by
  induction r generalizing w with
  | zero => simpa [ball, eq_comm] using h
  | succ r ih =>
    rcases (mem_ball_succ _ _ _ _).mp h with h | ⟨u, hu, e, he, eu, ew⟩
    · exact (mem_ball_succ _ _ _ _).mpr (Or.inl (ih h))
    · exact prepend_step ⟨e, he, ew, eu⟩ _ (ih hu)

private def restrictDegree (H : Finset (Edge n)) (d : Fin n → ℕ) (D : ℕ) :=
  H.filter (fun e => d e.lo ≤ D ∧ d e.hi ≤ D)

private theorem cut_ball {H : Finset (Edge n)} (d : Fin n → ℕ) {D : ℕ} {v : Fin n}
    (r : ℕ) (small : ∀ w ∈ ball H v r, d w ≤ D) : ball (restrictDegree H d D) v r = ball H v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hg := ball_grows H v (Nat.le_succ r)
    have prev := ih (fun w hw => small w (hg hw))
    ext w
    simp only [mem_ball_succ, prev]
    constructor
    · rintro (h | ⟨u,hu,e,he,eu,ew⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u,hu,e,(Finset.mem_filter.mp he).1,eu,ew⟩
    · rintro (h | ⟨u,hu,e,he,eu,ew⟩)
      · exact Or.inl h
      · have h' (x : Fin n) (hx : e.Incident x) : d x ≤ D :=
          small x ((mem_ball_succ _ _ _ _).mpr (Or.inr ⟨u,hu,e,he,eu,hx⟩))
        exact Or.inr ⟨u,hu,e,Finset.mem_filter.mpr ⟨he,h' _ (Or.inl rfl),h' _ (Or.inr rfl)⟩,eu,ew⟩

private theorem cut_degree (H : Finset (Edge n)) (d : Fin n → ℕ)
    (hdeg : ∀ v, (neighbors H v).card ≤ d v) (D : ℕ) (v : Fin n) :
    (neighbors (restrictDegree H d D) v).card ≤ D := by
  classical
  by_cases hv : d v ≤ D
  · refine (Finset.card_le_card ?_).trans ((hdeg v).trans hv)
    intro u hu
    have hs : step (restrictDegree H d D) v u := (Finset.mem_filter.mp hu).2
    obtain ⟨e,he,ev,eu⟩ := hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,(Finset.mem_filter.mp he).1,ev,eu⟩
  · have hz : neighbors (restrictDegree H d D) v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨e,he,ev,_⟩ := (Finset.mem_filter.mp hw).2
      have bounds := (Finset.mem_filter.mp he).2
      rcases ev with rfl | rfl
      · exact hv bounds.1
      · exact hv bounds.2
    simp [hz]

/-- If s assigns each root to a vertex attaining the largest degree in its
radius-r ball, every fiber has the same degree-dependent bound as the ball. -/
theorem charge_bounds (H : Finset (Edge n)) (d : Fin n → ℕ)
    (hdeg : ∀ v, (neighbors H v).card ≤ d v) (r : ℕ) :
    ∃ s : Fin n → Fin n,
      (∀ v, s v ∈ ball H v r ∧ ∀ u ∈ ball H v r, d u ≤ d (s v)) ∧
      (∀ v, (ball H v r).card ≤ (1+d (s v))^r) ∧
      (∀ w, (Finset.univ.filter (fun v => s v = w)).card ≤ (1+d w)^r) := by
  classical
  choose s inside largest using fun v => (ball H v r).exists_max_image d ⟨v,root_in_ball H v r⟩
  have eq (v) := cut_ball d r (largest v)
  refine ⟨s, fun v => ⟨inside v,largest v⟩, ?_, ?_⟩
  · intro v
    rw [← eq v]
    exact ball_card _ _ _ _ (cut_degree H d hdeg _)
  · intro w
    apply (Finset.card_le_card (t := ball (restrictDegree H d (d w)) w r) _).trans
      (ball_card _ _ _ _ (cut_degree H d hdeg _))
    intro v hv
    have h := (Finset.mem_filter.mp hv).2
    have hi := inside v
    rw [← eq v] at hi
    simpa only [← h] using ball_symm r hi

private theorem charge_sum (s : Fin n → Fin n) (d : Fin n → ℕ) (r p : ℕ)
    (A W : Finset (Fin n)) (maps : ∀ v ∈ A, s v ∈ W)
    (fiber : ∀ w, (Finset.univ.filter (fun v => s v = w)).card ≤ (1+d w)^r) :
    ∑ v ∈ A, (1+d (s v))^p ≤ ∑ w ∈ W, (1+d w)^(r+p) := by
  rw [← Finset.sum_fiberwise_of_maps_to' maps (fun w => (1+d w)^p)]
  apply Finset.sum_le_sum
  intro w _
  simp only [Finset.sum_const, nsmul_eq_mul, pow_add]
  apply Nat.mul_le_mul_right
  apply (Finset.card_le_card ?_).trans (fiber w)
  exact fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩

/-- Both deterministic moment estimates used after censoring. A contains the
nonisolated roots of interest and W contains their surviving neighborhoods. -/
theorem neighborhood_moments (H : Finset (Edge n)) (d : Fin n → ℕ)
    (hdeg : ∀ v, (neighbors H v).card ≤ d v) (r D b : ℕ)
    (A W : Finset (Fin n)) (surv : ∀ v ∈ A, ball H v r ⊆ W) :
    (∑ v ∈ A, (ball H v r).card^2 ≤ ∑ w ∈ W, (1+d w)^(r+2*r)) ∧
    (A.filter (fun v => ∃ u ∈ ball H v r, D < d u)).card * D^b ≤
      ∑ w ∈ W, (1+d w)^(r+b) := by
  obtain ⟨s,mem,bound,fiber⟩ := charge_bounds H d hdeg r
  have maps : ∀ v ∈ A, s v ∈ W := fun v hv => surv v hv (mem v).1
  constructor
  · apply (Finset.sum_le_sum (s := A) (fun v _ => Nat.pow_le_pow_left (bound v) 2)).trans
    simp_rw [← pow_mul, Nat.mul_comm r 2]
    exact charge_sum s d r (2*r) A W maps fiber
  · let bad := A.filter (fun v => ∃ u ∈ ball H v r, D < d u)
    have compare (v) (hv : v ∈ bad) : D^b ≤ (1+d (s v))^b := by
      obtain ⟨u,hu,hh⟩ := (Finset.mem_filter.mp hv).2
      have hm := (mem v).2 u hu
      exact Nat.pow_le_pow_left (by omega) b
    calc
      _ = ∑ _v ∈ bad, D^b := by simp [bad]
      _ ≤ _ := Finset.sum_le_sum compare
      _ ≤ _ := charge_sum s d r b bad W (fun v hv => maps v (Finset.mem_filter.mp hv).1) fiber

end MatchingPTAS.LocalPatterns
