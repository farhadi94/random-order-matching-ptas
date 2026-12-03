import MatchingPTAS.BipartiteDualAssignment
import MatchingPTAS.PriceMinimum

/-! Weighted bipartite duality on the original simple edges. A crossing
edge is oriented from the true to the false side. We zero-pad to a square
assignment indexed on the full vertex set; the matching and prices below
are then recovered on the original graph, with no dummy weight. -/
namespace MatchingPTAS.BipartiteDual
open Finset
variable {n : ℕ}

def row (side : Fin n → Bool) (e : Edge n) : Fin n := if side e.lo then e.lo else e.hi
def col (side : Fin n → Bool) (e : Edge n) : Fin n := if side e.lo then e.hi else e.lo

def Crossing (B : Finset (Edge n)) (side : Fin n → Bool) : Prop :=
  ∀ e ∈ B, side e.lo ≠ side e.hi

private theorem orient_inj (side : Fin n → Bool) (e f : Edge n)
    (hl : row side e = row side f) (hr : col side e = col side f) : e = f := by
  have he := e.lt
  have hf := f.lt
  cases ha : side e.lo <;> cases hb : side f.lo <;>
    simp only [row,col,ha,hb,Bool.false_eq_true,if_false,if_true] at hl hr
  · exact Edge.ext hr hl
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact Edge.ext hl hr

private theorem same_vertex (side : Fin n → Bool) (e : Edge n) (v : Fin n)
    (hcross : side e.lo ≠ side e.hi) (hi : e.Incident v) :
    (side v = true → row side e = v) ∧ (side v = false → col side e = v) := by
  rcases hi with rfl|rfl <;> cases h₁ : side e.lo <;> cases h₂ : side e.hi <;>
    simp_all [row,col]

private def matrix (B : Finset (Edge n)) (side : Fin n → Bool) (w : Edge n → ℕ)
    (i j : Fin n) : ℕ :=
  ∑ e ∈ B, if row side e = i ∧ col side e = j then w e else 0

private theorem matrix_edge (B : Finset (Edge n)) (side : Fin n → Bool) (w : Edge n → ℕ)
    (e : Edge n) (he : e ∈ B) : w e ≤ matrix B side w (row side e) (col side e) := by
  unfold matrix
  have h := single_le_sum (s := B)
    (f := fun f => if row side f = row side e ∧ col side f = col side e then w f else 0)
    (fun _ _ => Nat.zero_le _) he
  simpa using h

private theorem matrix_total (B : Finset (Edge n)) (side : Fin n → Bool) (w : Edge n → ℕ)
    (f : Fin n → Fin n) :
    (∑ i, matrix B side w i (f i)) = ∑ e ∈ B with f (row side e) = col side e, w e := by
  unfold matrix
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hh : f (row side e) = col side e
  · have hterm (i : Fin n) : (row side e = i ∧ col side e = f i) ↔ row side e = i := by
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl,hh.symm⟩
    simp [hterm,hh]
  · have hterm (i : Fin n) : ¬(row side e=i ∧ col side e = f i) := by
      rintro ⟨rfl,h⟩
      exact hh h.symm
    simp [hterm,hh]

private theorem permutation_matching (B : Finset (Edge n)) (side : Fin n → Bool)
    (hcross : Crossing B side) (f : Fin n → Fin n) (hinj : Function.Injective f) :
    IsMatching (B.filter (fun e => f (row side e) = col side e)) := by
  intro v e he a ha hev hav
  obtain ⟨heB,her⟩ := mem_filter.mp he
  obtain ⟨haB,har⟩ := mem_filter.mp ha
  have hec := same_vertex side e v (hcross e heB) hev
  have hac := same_vertex side a v (hcross a haB) hav
  cases hx : side v with
  | true =>
    have hrow := (hec.1 hx).trans (hac.1 hx).symm
    exact orient_inj side e a hrow (her.symm.trans ((congrArg f hrow).trans har))
  | false =>
    have hcol := (hec.2 hx).trans (hac.2 hx).symm
    exact orient_inj side e a (hinj (her.trans (hcol.trans har.symm))) hcol

/-- Weak duality, for the canonical graph matching rather than a product
representation. -/
theorem weak_duality (B M : Finset (Edge n)) (w : Edge n → ℕ) (p : Fin n → ℕ)
    (hm : Feasible B M) (hcover : ∀ e ∈ B, w e ≤ p e.lo+p e.hi) :
    ∑ e ∈ M, w e ≤ ∑ v, p v := by
  have he := sum_le_sum (fun e (he : e ∈ M) => hcover e (hm.1 he))
  apply he.trans
  exact_mod_cast Price.sum_endpoints_le M hm.2 (fun v => (p v:ℝ)) (by intro v; positivity)

/-- There are optimal integral prices and a maximum-weight matching with
equal value on the actual crossing edge set. The prices can be clipped
to the maximum weight W without losing feasibility or equality. -/
theorem exists_clipped_dual (B : Finset (Edge n)) (side : Fin n → Bool)
    (w : Edge n → ℕ) (W : ℕ) (cross : Crossing B side) (cap : ∀ e ∈ B, w e ≤ W) :
    ∃ (M : Finset (Edge n)) (p : Fin n → ℕ), Feasible B M ∧
      (∀ v, p v ≤ W) ∧ (∀ e ∈ B, w e ≤ p e.lo+p e.hi) ∧
      (∑ v, p v) = ∑ e ∈ M, w e ∧
      (∀ N, Feasible B N → (∑ e ∈ N, w e) ≤ ∑ e ∈ M, w e) := by
  classical
  obtain ⟨pl,qr,f,hcover,hbij,_,hvalue⟩ :=
    Assignment.exists_nat_assignment_dual (matrix B side w)
  let M := B.filter (fun e => f (row side e) = col side e)
  have hM : Feasible B M := ⟨filter_subset _ _,permutation_matching B side cross f hbij.1⟩
  have hcost : (∑ v, pl v) + (∑ v, qr v) = ∑ e ∈ M, w e :=
    hvalue.trans (matrix_total B side w f)
  let y (v : Fin n) := if side v then pl v else qr v
  let p (v : Fin n) := min W (y v)
  have hc (e : Edge n) (he : e ∈ B) : w e ≤ y e.lo+y e.hi := by
    have h := (matrix_edge B side w e he).trans (hcover (row side e) (col side e))
    have hne := cross e he
    cases h₁ : side e.lo <;> cases h₂ : side e.hi <;> simp_all [y,row,col,add_comm]
  have hc' (e : Edge n) (he : e ∈ B) : w e ≤ p e.lo+p e.hi := by
    have h := hc e he
    have hw := cap e he
    dsimp [p]
    omega
  have hle : (∑ v, p v) ≤ ∑ e ∈ M, w e := calc
    _ ≤ ∑ v, (pl v+qr v) := sum_le_sum (by
      intro v _
      apply (min_le_right W (y v)).trans
      dsimp [y]
      split <;> omega)
    _ = _ := by rw [sum_add_distrib,hcost]
  have heq := le_antisymm hle (weak_duality B M w p hM hc')
  exact ⟨M,p,hM,fun v => min_le_left _ _,hc',heq,
    fun N hN => (weak_duality B N w p hN hc').trans_eq heq⟩


/-- The old regularized matching potential in the manuscript is at most
`(1 + m*W/2)` times the graph model's offline optimum. The edge penalty
vanishes on the clipped dual, so there is no assumption on its multiplier
`k`. In the application `m = λ / W`. -/
theorem potential_le_optimum (B : Finset (Edge n)) (side : Fin n → Bool)
    (w : Edge n → ℕ) (W : ℕ) (cross : Crossing B side) (cap : ∀ e ∈ B, w e ≤ W)
    (m k : ℝ) (hm : 0 ≤ m) :
    Price.potential B (fun e => (w e:ℝ)) m k (W:ℝ) (by positivity) ≤
      (1+m*(W:ℝ)/2)*
        (weight (fun e => (w e:ℚ)) (optimumMatching B (fun e => (w e:ℚ))) : ℝ) := by
  classical
  obtain ⟨M,p,hM,hbound,hcovers,hvalue,_⟩ := exists_clipped_dual B side w W cross cap
  let wr : Edge n → ℝ := fun e => w e
  let y : Fin n → ℝ := fun v => p v
  let F := 1+m*(W:ℝ)/2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hbox : Price.InBox (W:ℝ) y := fun v => ⟨by dsimp [y]; positivity,
    by dsimp [y]; exact_mod_cast hbound v⟩
  have hd (e : Edge n) (he : e ∈ B) : Price.deficit wr y e=0 := by
    have h : wr e ≤ y e.lo+y e.hi := by
      dsimp [wr,y]
      exact_mod_cast hcovers e he
    exact max_eq_right (by linarith)
  have hv (v : Fin n) : y v+m/2*(y v)^2 ≤ F*y v := by
    dsimp [F]
    nlinarith only [mul_nonneg (mul_nonneg hm (hbox v).1) (sub_nonneg.mpr (hbox v).2)]
  have hcost : (∑ v, y v) = ∑ e ∈ M, wr e := by
    dsimp [wr,y]
    exact_mod_cast hvalue
  have hinj := (optimumMatching_spec B (fun e => (w e:ℚ))).2 M hM
  have hsum : ((weight (fun e => (w e:ℚ)) M):ℝ) = ∑ e ∈ M, wr e := by
    calc
      _ = ∑ e ∈ M, ((w e:ℚ):ℝ) := map_sum (Rat.castHom ℝ) (fun e => (w e:ℚ)) M
      _ = _ := by simp [wr]

  have hopt : (∑ e ∈ M, wr e) ≤
      ((weight (fun e => (w e:ℚ)) (optimumMatching B (fun e => (w e:ℚ)))) : ℝ) := by
    rw [← hsum]
    exact (Rat.cast_le (K := ℝ)).2 hinj
  change Price.potential B wr m k W _ ≤ F*_
  calc
    _ ≤ Price.objective B wr m k y :=
      (Price.exists_price_minimum B wr m k W (by positivity)).choose_spec.2 y hbox
    _ = ∑ v, (y v + m/2*(y v)^2) := by
      unfold Price.objective
      have hz : (∑ e ∈ B, k/2*(Price.deficit wr y e)^2) = 0 :=
        sum_eq_zero (fun e he => by simp [hd e he])
      rw [hz, add_zero]
    _ ≤ ∑ v, F*y v := sum_le_sum (fun v _ => hv v)
    _ = F*(∑ v, y v) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcost.le.trans hopt) hF

end MatchingPTAS.BipartiteDual
