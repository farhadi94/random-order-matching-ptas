import MatchingPTAS.PriceMinimum

/-! Perturbing the regularized optimum on a small set of vertices. -/
namespace MatchingPTAS.Price

variable {n : ℕ}

private noncomputable def raised (W : ℝ) (Y : Finset (Fin n)) (p : Fin n → ℝ) (v : Fin n) :=
  if v ∈ Y then W else p v

private theorem raised_in_box {W : ℝ} (hW : 0 ≤ W) (Y : Finset (Fin n))
    {p : Fin n → ℝ} (hp : InBox W p) : InBox W (raised W Y p) := by
  intro v
  by_cases h : v ∈ Y <;> simp [raised, h, hp v, hW]

/-- Every edge touching a raised coordinate has zero deficit. -/
private theorem raised_deficit (w : Edge n → ℝ) {W : ℝ} (hW : 0 ≤ W) (Y : Finset (Fin n))
    {p : Fin n → ℝ} (hp : InBox W p) (e : Edge n) (hw : w e ≤ W) :
    deficit w (raised W Y p) e = if e.lo ∉ Y ∧ e.hi ∉ Y then deficit w p e else 0 := by
  by_cases hl : e.lo ∈ Y
  · simp only [hl, not_true_eq_false, false_and, if_false]
    have heq : raised W Y p e.lo = W := if_pos hl
    apply max_eq_right
    linarith [(raised_in_box hW Y hp e.hi).1]
  · by_cases hh : e.hi ∈ Y
    · simp only [hl, hh, not_false_eq_true, not_true_eq_false, and_false, if_false]
      have heq : raised W Y p e.hi = W := if_pos hh
      apply max_eq_right
      linarith [(raised_in_box hW Y hp e.lo).1]
    · simp [deficit, raised, hl, hh]

theorem change_vertices (B C : Finset (Edge n)) (w : Edge n → ℝ)
    (m k W : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k) (hW : 0 ≤ W) (Y : Finset (Fin n))
    (agree : ∀ e ∈ C, e.lo ∉ Y → e.hi ∉ Y → e ∈ B)
    (hw : ∀ e ∈ C, w e ≤ W) :
    potential C w m k W hW ≤ potential B w m k W hW + Y.card*(W + m/2*W^2) := by
  let p := bestPrices B w m k W hW
  let z := raised W Y p
  let fee := W + m/2*W^2
  have hp : InBox W p := (exists_price_minimum B w m k W hW).choose_spec.1
  have hz : InBox W z := raised_in_box hW _ hp
  have mins := (exists_price_minimum C w m k W hW).choose_spec.2 z hz
  change potential C w m k W hW ≤ objective C w m k z at mins
  apply mins.trans
  change objective C w m k z ≤ objective B w m k p + Y.card*fee
  have vert (v : Fin n) :
      z v + m/2*(z v)^2 ≤ (p v + m/2*(p v)^2) + if v ∈ Y then fee else 0 := by
    by_cases hv : v ∈ Y
    · have hpos := (hp v).1
      have hquad : 0 ≤ m/2*(p v)^2 := by positivity
      simp only [z, raised, hv, if_true, fee]
      linarith
    · simp [z, raised, hv]
  have vs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => vert v)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at vs
  let D := C.filter (fun e => e.lo ∉ Y ∧ e.hi ∉ Y)
  have sub : D ⊆ B := by
    intro e he
    obtain ⟨hc, hl, hh⟩ := Finset.mem_filter.mp he
    exact agree e hc hl hh
  have fees :
      (∑ e ∈ C, k/2*(deficit w z e)^2) ≤ ∑ e ∈ B, k/2*(deficit w p e)^2 := by
    calc
      _ = ∑ e ∈ D, k/2*(deficit w p e)^2 := by
        rw [show D = _ from rfl, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e he
        rw [show z = _ from rfl, raised_deficit w hW Y hp e (hw e he)]
        split <;> simp_all
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  simp only [objective, Finset.sum_add_distrib]
  linarith only [vs, fees]

end MatchingPTAS.Price
