import MatchingPTAS.PriceRoundGrid
import MatchingPTAS.PriceRestriction

/-! Weighted matching and price losses caused by deleting vertices in one round. -/
namespace MatchingPTAS.PriceRound
open Finset MatchingPTAS.Price
variable {n : ℕ}

def clear (Y : Finset (Fin n)) (M : Finset (Edge n)) : Finset (Edge n) :=
  M.filter fun e => e.lo ∉ Y ∧ e.hi ∉ Y

theorem clear_card (Y : Finset (Fin n)) (M : Finset (Edge n)) (hM : IsMatching M) :
    (M.card:ℝ) ≤ (clear Y M).card + (Y.card:ℝ) := by
  classical
  let f (v : Fin n) : ℝ := if v ∈ Y then 1 else 0
  have hs := sum_endpoints_le M hM f (by intro v; dsimp [f]; split <;> norm_num)
  have h := sum_le_sum (s := M) (f := fun _ => (1:ℝ))
    (g := fun e => (if e.lo ∉ Y ∧ e.hi ∉ Y then (1:ℝ) else 0) + (f e.lo+f e.hi)) (by
      intro e _
      by_cases hl : e.lo ∈ Y <;> by_cases hh : e.hi ∈ Y <;> simp [hl,hh,f])
  rw [sum_add_distrib] at h
  have hc : (∑ e ∈ M, if e.lo ∉ Y ∧ e.hi ∉ Y then (1:ℝ) else 0) = (clear Y M).card := by
    rw [← sum_filter]; simp [clear]
  have hy : ∑ v, f v = (Y.card:ℝ) := by simp [f]
  rw [hc] at h
  rw [hy] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  linarith

def mass (w : Edge n → ℕ) (M : Finset (Edge n)) : ℝ := ∑ e ∈ M, (w e:ℝ)

theorem clear_mass (Y : Finset (Fin n)) (M : Finset (Edge n)) (hM : IsMatching M)
    (w : Edge n → ℕ) (W : ℕ) (hcap : ∀ e ∈ M, w e ≤ W) :
    mass w M ≤ mass w (clear Y M) + W*(Y.card:ℝ) := by
  classical
  let A := clear Y M
  have hA : A ⊆ M := filter_subset _ _
  have hc := clear_card Y M hM
  have hsub : ((M \ A).card:ℝ) ≤ Y.card := by
    have h := card_sdiff_add_card_eq_card hA
    have h' : ((M \ A).card:ℝ) + A.card = M.card := by exact_mod_cast h
    change (M.card:ℝ) ≤ A.card+Y.card at hc
    linarith
  have hsum := sum_le_sum (s := M \ A) (f := fun e => (w e:ℝ)) (g := fun _ => (W:ℝ)) (by
    intro e he; exact_mod_cast hcap e (mem_sdiff.mp he).1)
  have hsplit := sum_sdiff hA (f := fun e => (w e:ℝ))
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ (W:ℝ))
  change (∑ e ∈ M, (w e:ℝ)) ≤ (∑ e ∈ A, (w e:ℝ)) + _
  linarith

noncomputable def opt (G : Finset (Edge n)) (w : Edge n → ℕ) : ℝ :=
  mass w (optimumMatching G (fun e => (w e:ℚ)))

theorem weight_cast (M : Finset (Edge n)) (w : Edge n → ℕ) :
    ((weight (fun e => (w e:ℚ)) M):ℝ) = mass w M := by
  calc
    _ = ∑ e ∈ M, ((w e:ℚ):ℝ) := map_sum (Rat.castHom ℝ) (fun e => (w e:ℚ)) M
    _ = _ := by simp [mass]

theorem mass_le_opt (G M : Finset (Edge n)) (w : Edge n → ℕ) (h : Feasible G M) :
    mass w M ≤ opt G w := by
  unfold opt
  rw [← weight_cast, ← weight_cast]
  exact (Rat.cast_le (K := ℝ)).2 ((optimumMatching_spec G _).2 M h)

theorem opt_change (B S : Finset (Edge n)) (Y : Finset (Fin n)) (w : Edge n → ℕ)
    (W : ℕ) (hcap : ∀ e ∈ B, w e ≤ W)
    (agree : ∀ e ∈ B, e.lo ∉ Y → e.hi ∉ Y → e ∈ S) :
    opt B w ≤ opt S w + W*(Y.card:ℝ) := by
  let M := optimumMatching B (fun e => (w e:ℚ))
  have hf : Feasible B M := (optimumMatching_spec B _).1
  have hcl : Feasible S (clear Y M) := by
    refine ⟨?_,hf.2.mono (filter_subset _ _)⟩
    intro e he
    obtain ⟨h,hl,hr⟩ := mem_filter.mp he
    exact agree e (hf.1 h) hl hr
  exact (clear_mass Y M hf.2 w W (fun e he => hcap e (hf.1 he))).trans
    (add_le_add (mass_le_opt S _ w hcl) (le_refl _))

theorem prices_le_potential (B : Finset (Edge n)) (w : Edge n → ℝ) (m k W : ℝ)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hW : 0 ≤ W) :
    (∑ v, bestPrices B w m k W hW v) ≤ potential B w m k W hW := by
  unfold potential objective
  exact le_add_of_le_of_nonneg (sum_le_sum (by intro v _; exact le_add_of_nonneg_right (by positivity)))
    (sum_nonneg (by intro e _; positivity))

/-- A matching whose weight exceeds its available vertex prices by 24τ ω
has at least 16τ ω/W distinct large-deficit edges. -/
theorem many_large_deficits (Q : Finset (Edge n)) (hQ : IsMatching Q)
    (w : Edge n → ℕ) (W : ℕ) (hcap : ∀ e ∈ Q, w e ≤ W)
    (y : Fin n → ℝ) (hy : ∀ v, 0 ≤ y v) (τ ω : ℝ) (ht : 0 ≤ τ)
    (hcard : (Q.card:ℝ) ≤ ω) (hgap : (∑ v, y v) + 24*τ*ω ≤ mass w Q) :
    ∃ D ⊆ Q, IsMatching D ∧ 16*τ*ω ≤ W*(D.card:ℝ) ∧
      ∀ e ∈ D, 8*τ ≤ deficit (fun e => (w e:ℝ)) y e := by
  classical
  let d (e : Edge n) := deficit (fun e => (w e:ℝ)) y e
  let D := Q.filter (fun e => 8*τ ≤ d e)
  have edges := sum_le_sum (s := Q) (f := fun e => (w e:ℝ))
    (g := fun e => (y e.lo+y e.hi)+d e) (by
      intro e _; dsimp [d,deficit]; linarith [le_max_left ((w e:ℝ)-y e.lo-y e.hi) 0])
  rw [sum_add_distrib] at edges
  have hdef := sum_le_sum (s := Q) (f := d)
    (g := fun e => 8*τ+(if 8*τ ≤ d e then (W:ℝ) else 0)) (by
      intro e he
      by_cases hh : 8*τ ≤ d e
      · rw [if_pos hh]
        have hw : (w e:ℝ) ≤ W := by exact_mod_cast hcap e he
        have ub : d e ≤ (W:ℝ) := max_le (by linarith [hy e.lo,hy e.hi]) (by positivity)
        linarith
      · simp [hh, (le_of_not_ge hh)])
  rw [sum_add_distrib, ← sum_filter] at hdef
  simp only [sum_const,nsmul_eq_mul] at hdef
  have hc := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8*τ)
  have hv := sum_endpoints_le Q hQ y hy
  unfold mass at hgap
  refine ⟨D,filter_subset _ _,hQ.mono (filter_subset _ _),?_, fun e he => (mem_filter.mp he).2⟩
  dsimp [D]
  linarith only [hgap,edges,hdef,hc,hv]

end MatchingPTAS.PriceRound
