import MatchingPTAS.ImprovementOrdered
import Mathlib.Tactic.Ring

/-! # Many disjoint short improvements on arbitrary matchings

A comparison whose advantage is at least `Ω/q` has vertex-disjoint
positive exchanges on at most `64 W q` vertices each. They are actual
feasible matching replacements using only the comparison's new edges.
All incumbent partners of an improvement lie in its own region.
-/
namespace MatchingPTAS.Improvement
variable {n : ℕ}

/-- The support of a feasible improvement, expressed on original edges. -/
def LocalGain (M P : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n)) : Prop :=
  (∀ e ∈ M, e.lo ∈ s ↔ e.hi ∈ s) ∧
  ∃ next, IsMatching next ∧ value w M + 1 ≤ value w next ∧
    (∀ e ∈ next \ M, e ∈ P ∧ e.lo ∈ s ∧ e.hi ∈ s) ∧
    (∀ e ∈ M \ next, e.lo ∈ s ∧ e.hi ∈ s)

private theorem weight_of_count (w : Edge n → ℕ) (W : ℕ) (E : Finset (Edge n))
    (bound : ∀ e ∈ E, w e ≤ W) : value w E ≤ E.card * W := by
  calc
    _ ≤ ∑ _e ∈ E, W := Finset.sum_le_sum bound
    _ = _ := by simp

private theorem class_edge_count (E Q : Finset (Edge n)) (hm : IsMatching Q)
    (s : Finset (Fin n)) : (inside (vertexClass E) {s} Q).card ≤ s.card := by
  apply Finset.card_le_card_of_injOn Edge.lo
  · intro e he
    have h : vertexClass E e.lo = s := Finset.mem_singleton.mp (Finset.mem_filter.mp he).2
    rw [← h]
    exact mem_vertexClass.mpr rfl
  · intro e he f hf eq
    exact hm e.lo e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
      (.inl rfl) (.inl eq)

/-- Positive integer weights at most `W`. The benchmark `Ω` may be any
quantity dominating the cardinalities of both matchings (in particular
the optimum integer weight). No decomposition, separator or short-path
certificate is assumed. The accuracy convention is 1/q. -/
theorem many_ordered_short_exchanges {M P : Finset (Edge n)} (hm : IsMatching M) (hp : IsMatching P)
    (w : Edge n → ℕ) (W q Ω : ℕ) (hW : 0 < W) (hq : 0 < q)
    (bounded : ∀ e ∈ P, w e ≤ W) (mcard : M.card ≤ Ω) (pcard : P.card ≤ Ω)
    (gap : Ω + q * value w M ≤ q * value w P) :
    ∃ sets : Finset (Finset (Fin n)),
      Ω ≤ (128 * (W*q)^2) * sets.card ∧
      (∀ s ∈ sets, s.card ≤ 64 * W * q ∧ LocalGain M P w s ∧ OrderedGain M P w s) ∧
      (∀ s ∈ sets, ∀ t ∈ sets, s ≠ t → Disjoint s t) := by
  classical
  let k := 32 * W * q
  have hk : 0 < k := Nat.mul_pos (Nat.mul_pos (by decide) hW) hq
  obtain ⟨K,sub,cut,small⟩ := comparison_cut hm hp k hk
  let E := M ∪ K
  let key := vertexClass E
  let labels := E.image (fun e => key e.lo)
  have cE : Closed key E := vertexClass_closed E
  have cM : Closed key M := fun e he => cE e (Finset.mem_union_left _ he)
  have cK : Closed key K := fun e he => cE e (Finset.mem_union_right _ he)
  have cap (s : Finset (Fin n)) (hne : (inside key {s} K).Nonempty) : s.card ≤ 2*k := by
    obtain ⟨e,he⟩ := hne
    have eq : key e.lo = s := Finset.mem_singleton.mp (Finset.mem_filter.mp he).2
    rw [← eq]; exact small e (Finset.mem_filter.mp he).1
  have capweight (s : Finset (Fin n)) : value w (inside key {s} K) ≤ (2*k)*W := by
    by_cases h : (inside key {s} K).Nonempty
    · exact (weight_of_count w W _ (fun e he => bounded e (sub (Finset.mem_filter.mp he).1))).trans
        (Nat.mul_le_mul_right W ((class_edge_count E K (hp.mono sub) s).trans (cap s h)))
    · have hn : inside key {s} K = ∅ := by simpa using h
      simp [hn, value]
  obtain ⟨sets,subl,ledger,actual⟩ := many_improvements (key := key) labels hm hp sub cM cK
    (fun _ he => Finset.mem_image_of_mem _ he) w ((2*k)*W) (fun i _ => capweight i)
  have loss := weight_of_count w W (P \ K) (fun e he => bounded e (Finset.mem_sdiff.mp he).1)
  have half : (2*q)*value w (P \ K) ≤ Ω := by
    have h₁ := Nat.mul_le_mul_left k loss
    have h₂ := Nat.mul_le_mul_right W cut
    have low : k * value w (P \ K) ≤ (8*(M.card+P.card))*W := by
      rw [Nat.mul_assoc] at h₂
      exact h₁.trans h₂
    have high : (8*(M.card+P.card))*W ≤ (16*W)*Ω := by
      calc
        _ ≤ (8*(Ω+Ω))*W :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add mcard pcard))
        _ = _ := by ring
    have h₄ : 0 < 16*W := Nat.mul_pos (by decide) hW
    apply Nat.le_of_mul_le_mul_left _ h₄
    calc
      _ = k * value w (P \ K) := by dsimp [k]; ring
      _ ≤ _ := low.trans high
  have boundSets : Ω ≤ 128*(W*q)^2*sets.card := by
    have h₁ := Nat.mul_le_mul_left q ledger
    simp only [Nat.mul_add] at h₁
    have h₂ : Ω ≤ q * value w (P \ K) + q * (sets.card * (2*k*W)) := by omega
    have h₃ : Ω ≤ 2 * (q * (sets.card * (2*k*W))) := by
      rw [Nat.mul_assoc] at half
      omega
    calc
      Ω ≤ _ := h₃
      _ = _ := by dsimp [k]; ring
  have isClass {s} (hs : s ∈ sets) : ∃ v, key v = s := by
    obtain ⟨e,_,h⟩ := Finset.mem_image.mp (subl hs)
    exact ⟨e.lo,h⟩
  have memClass {s} (hs : s ∈ sets) (v : Fin n) : v ∈ s ↔ key v = s := by
    obtain ⟨u,rfl⟩ := isClass hs
    exact ⟨fun h => vertexClass_eq_of_mem h, fun h => h ▸ mem_vertexClass.mpr rfl⟩
  refine ⟨sets,boundSets,?_,?_⟩
  · intro s hs
    obtain ⟨nm,better⟩ := actual s hs
    have nonempty : (inside key {s} K).Nonempty := by
      by_contra hn
      have none : inside key {s} K = ∅ := by simpa using hn
      have h := value_flip key {s} M K w
      have hz : value w (inside key {s} K) = 0 := by simp [none,value]
      omega
    obtain ⟨v,hv⟩ := isClass hs
    refine ⟨(cap s nonempty).trans_eq (by dsimp [k]; ring), ?_,
      orderedGain_of_component hm hp sub w s hv ⟨nm,better⟩⟩
    have stab (e : Edge n) (he : e ∈ E) : e.lo ∈ s ↔ e.hi ∈ s := by
      rw [memClass hs, memClass hs, cE e he]
    refine ⟨fun e he => stab e (Finset.mem_union_left _ he), _, nm, better, ?_, ?_⟩
    · intro e he
      obtain ⟨hin,hnm⟩ := Finset.mem_sdiff.mp he
      rcases Finset.mem_union.mp hin with ho | hi
      · exact (hnm (Finset.mem_filter.mp ho).1).elim
      · obtain ⟨hk,htag⟩ := Finset.mem_filter.mp hi
        have hl := (memClass hs e.lo).mpr (Finset.mem_singleton.mp htag)
        exact ⟨sub hk, hl,(stab e (Finset.mem_union_right _ hk)).mp hl⟩
    · intro e he
      obtain ⟨hem, hn⟩ := Finset.mem_sdiff.mp he
      have htag : key e.lo = s := by
        by_contra hz
        exact hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hem, by simpa using hz⟩))
      have hl := (memClass hs e.lo).mpr htag
      exact ⟨hl,(stab e (Finset.mem_union_left _ hem)).mp hl⟩
  · intro s hs t ht hne
    exact Finset.disjoint_left.mpr (fun v hv hv' =>
      hne (((memClass hs v).mp hv).symm.trans ((memClass ht v).mp hv')))

/-- The same theorem when only the support and physical matching gains
are needed by a caller. -/
theorem many_short_exchanges {M P : Finset (Edge n)} (hm : IsMatching M) (hp : IsMatching P)
    (w : Edge n → ℕ) (W q Ω : ℕ) (hW : 0 < W) (hq : 0 < q)
    (bounded : ∀ e ∈ P, w e ≤ W) (mcard : M.card ≤ Ω) (pcard : P.card ≤ Ω)
    (gap : Ω + q * value w M ≤ q * value w P) :
    ∃ sets : Finset (Finset (Fin n)),
      Ω ≤ (128 * (W*q)^2) * sets.card ∧
      (∀ s ∈ sets, s.card ≤ 64 * W * q ∧ LocalGain M P w s) ∧
      (∀ s ∈ sets, ∀ t ∈ sets, s ≠ t → Disjoint s t) := by
  obtain ⟨sets,qty,good,dis⟩ := many_ordered_short_exchanges hm hp w W q Ω hW hq bounded mcard pcard gap
  exact ⟨sets,qty, fun s hs => ⟨(good s hs).1,(good s hs).2.1⟩,dis⟩

end MatchingPTAS.Improvement
