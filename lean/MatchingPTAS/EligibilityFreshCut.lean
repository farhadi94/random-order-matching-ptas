import MatchingPTAS.EligibilityStability
import MatchingPTAS.ClockPrefixLoss

/-! The fresh bounded-degree subgraph is exactly a vertex deletion, with
an explicit bound on the number of sampled endpoints and high-degree
vertices. -/
namespace MatchingPTAS.EligibilityStability
open Finset LocalPatterns PriceRound ClockPrefix Concentration
variable {n m K : ℕ}

noncomputable def dense (B : Finset (Edge n)) (d : ℕ) :=
  univ.filter (fun v => d<(incident B v).card)
noncomputable def removed (B D : Finset (Edge n)) (d : ℕ) :=
  coveredVertices D ∪ dense (clear (coveredVertices D) B) d

theorem fresh_trim_eq (B D : Finset (Edge n)) (d : ℕ) :
    trim (clear (coveredVertices D) B) d=clear (removed B D d) B := by
  classical
  ext e
  let X := coveredVertices D
  let H := clear X B
  have dm (v) : v ∈ dense H d ↔ d < (incident H v).card := by
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  change e ∈ trim H d ↔ e ∈ clear (X ∪ dense H d) B
  constructor
  · intro he
    obtain ⟨hh,hd₁,hd₂⟩ := mem_filter.mp he
    obtain ⟨hb,hx₁,hx₂⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hb,fun h => (mem_union.mp h).elim hx₁ (fun h' => (not_lt_of_ge hd₁) ((dm _).mp h')),
      fun h => (mem_union.mp h).elim hx₂ (fun h' => (not_lt_of_ge hd₂) ((dm _).mp h'))⟩
  · intro he
    obtain ⟨hb,lo,hi⟩ := mem_filter.mp he
    have hH : e ∈ H := mem_filter.mpr ⟨hb,fun h => lo (mem_union_left _ h),fun h => hi (mem_union_left _ h)⟩
    exact mem_filter.mpr ⟨hH,le_of_not_gt (fun h => lo (mem_union_right _ ((dm _).mpr h))),
      le_of_not_gt (fun h => hi (mem_union_right _ ((dm _).mpr h)))⟩

private theorem degree_total (H : Finset (Edge n)) : ∑ v, (incident H v).card=2*H.card := by
  classical
  have card (v) : (incident H v).card = ∑ e ∈ H, if e.Incident v then 1 else 0 := by
    simp [incident]
  simp_rw [card]
  rw [sum_comm]
  have ends (e : Edge n) : (∑ v, if e.Incident v then (1:ℕ) else 0)=2 := by
    have pair : (univ.filter e.Incident)={e.lo,e.hi} := by ext; simp [Edge.Incident]
    rw [←sum_filter,pair]; simp [e.lt.ne]
  simp [ends,mul_comm]

theorem removed_card (B D : Finset (Edge n)) (d : ℕ) :
    (removed B D d).card ≤ 2*D.card+(dense (clear (coveredVertices D) B) d).card ∧
    (d+1)*(dense (clear (coveredVertices D) B) d).card ≤ 2*B.card := by
  let H := clear (coveredVertices D) B
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add_right (card_coveredVertices_le D) _),?_⟩
  let Z := dense H d
  have h := sum_le_sum (s:=Z) (f:=fun _ => d+1) (g:=fun v => (incident H v).card)
    (fun v hv => (mem_filter.mp hv).2)
  simp only [sum_const,nsmul_eq_mul] at h
  have hfull := sum_le_sum_of_subset_of_nonneg (subset_univ Z) (fun v _ _ => Nat.zero_le ((incident H v).card))
  rw [degree_total] at hfull
  have upper := card_le_card (show H ⊆ B from filter_subset _ _)
  change (d+1)*Z.card ≤ 2*B.card
  rw [Nat.mul_comm (d+1)]
  exact_mod_cast (h.trans hfull).trans (Nat.mul_le_mul_left 2 upper)

/-- Uniformly selecting a short interval of original edge clocks realizes
the fresh endpoint sample. This bound includes high-degree removals even
when the residual graph has a large original maximum degree. -/
theorem fresh_cut_tail (e : Fin m → Edge n) (S : Finset (Fin (K+1))) (d : ℕ)
    (η A ξ r : ℝ) (hη : 0 ≤ η) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (sparse : (m:ℝ) ≤ A*r) (interval : (S.card:ℝ)/(K+1) ≤ η)
    (small : 6*η*A+2*A/(d+1) ≤ ξ) :
    let B := univ.image e
    let D := fun z : Fin m → Fin (K+1) => (univ.filter (fun i => z i ∈ S)).image e
    productMean (fun _ => clockLaw K) (fun z =>
      if ξ*r < ((removed B (D z) d).card:ℝ) then (1:ℝ) else 0) ≤ Real.exp (-η*m) := by
  classical
  let B := univ.image e
  let D (z : Fin m → Fin (K+1)) := (univ.filter (fun i => z i ∈ S)).image e
  have h := early_clock_tail S (fun _ : Fin m => (1:ℝ)) 1 η (by norm_num) (by simp) interval
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,div_one] at h
  change productMean _ (fun z => if ξ*r < ((removed B (D z) d).card:ℝ) then (1:ℝ) else 0) ≤ Real.exp (-η*m)
  rw [neg_mul]; apply le_trans _ h
  apply product_mono
  intro z
  have ct : ((D z).card:ℝ) ≤ marked S (fun _ => 1) z := by
    unfold marked
    rw [←sum_filter]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (show ((D z).card:ℝ) ≤ ((univ.filter (fun i => z i ∈ S)).card:ℝ) by exact_mod_cast card_image_le)
  have hb : (B.card:ℝ) ≤ m := by exact_mod_cast (card_image_le.trans_eq (card_univ (α := Fin m))).trans_eq (Fintype.card_fin m)
  obtain ⟨x,y⟩ := removed_card B (D z) d
  let high := (dense (clear (coveredVertices (D z)) B) d).card
  have hY : ((removed B (D z) d).card:ℝ) ≤ 2*(D z).card+high := by exact_mod_cast x
  have hhigh : (high:ℝ) ≤ (2*A/(d+1))*r := by
    have h₀ : ((d:ℝ)+1)*high ≤ 2*(B.card:ℝ) := by exact_mod_cast y
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)]
    linarith only [h₀,hb,sparse]
  change (if ξ*r < ((removed B (D z) d).card:ℝ) then (1:ℝ) else 0) ≤ _
  split_ifs with large clock clock
  · norm_num
  · exfalso
    have h₁ := mul_le_mul_of_nonneg_left sparse (by positivity : 0 ≤ 6*η)
    have h₂ := mul_le_mul_of_nonneg_right small hr
    linarith only [large,clock,ct,hY,hhigh,h₁,h₂]
  all_goals norm_num

/-- A sparse graph with fewer labels than the deletion budget is safe
deterministically. This gives a uniform tail in r, including small m. -/
theorem fresh_cut_rank_tail (e : Fin m → Edge n) (S : Finset (Fin (K+1))) (d : ℕ)
    (η A ξ r : ℝ) (hη : 0 ≤ η) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (sparse : (m:ℝ) ≤ A*r) (interval : (S.card:ℝ)/(K+1) ≤ η)
    (small : 6*η*A+2*A/(d+1) ≤ ξ) :
    let B := univ.image e
    let D := fun z : Fin m → Fin (K+1) => (univ.filter (fun i => z i ∈ S)).image e
    productMean (fun _ => clockLaw K) (fun z =>
      if ξ*r < ((removed B (D z) d).card:ℝ) then (1:ℝ) else 0) ≤ Real.exp (-η*(ξ*r/4)) := by
  classical
  by_cases few : 4*(m:ℝ) ≤ ξ*r
  · have size (A : Finset (Fin m)) : (A.image e).card ≤ m :=
      card_image_le.trans ((card_le_card (subset_univ A)).trans_eq (by simp))
    have safe (z : Fin m → Fin (K+1)) :
        ((removed (univ.image e) ((univ.filter (fun i => z i ∈ S)).image e) d).card:ℝ) ≤ ξ*r := by
      obtain ⟨h,h'⟩ := removed_card (univ.image e) ((univ.filter (fun i => z i ∈ S)).image e) d
      have hhi := (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans h'
      have bound := (h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (size _)) (hhi.trans (Nat.mul_le_mul_left _ (size _)))))
      have total : (removed (univ.image e) ((univ.filter (fun i => z i ∈ S)).image e) d).card ≤ 4*m := by omega
      exact (show ((removed _ _ _).card:ℝ) ≤ 4*(m:ℝ) by exact_mod_cast total).trans few
    simp only [not_lt_of_ge (safe _),if_false,productMean_explicit,mul_zero,sum_const_zero]
    positivity
  · apply (fresh_cut_tail e S d η A ξ r hη hA hr sparse interval small).trans
    apply Real.exp_le_exp.mpr
    have hm : ξ*r/4 ≤ m := by linarith
    exact mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hη)

theorem fresh_opt_loss (B D : Finset (Edge n)) (d W : ℕ) (w : Edge n → ℕ)
    (weights : ∀ e ∈ B, w e ≤ W) :
    opt B w ≤ opt (trim (clear (coveredVertices D) B) d) w+W*((removed B D d).card:ℝ) := by
  rw [fresh_trim_eq]
  exact opt_change B _ _ w W weights (fun _ hb hl hh => mem_filter.mpr ⟨hb,hl,hh⟩)

end MatchingPTAS.EligibilityStability
