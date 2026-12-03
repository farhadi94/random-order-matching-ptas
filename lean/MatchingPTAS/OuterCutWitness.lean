import MatchingPTAS.OuterCutSwitch
import MatchingPTAS.OuterCutProbability

/-! The alternating exchange, its target color pattern and its read set
are all fixed from the two matchings before coloring the vertices. -/
namespace MatchingPTAS.OuterCut
open Finset Improvement Concentration PriceRound
open scoped Classical
variable {n : ℕ}

def Witness (G H M P : Finset (Edge n)) (w : Edge n → ℕ) (χ : Fin n → Bool) (gain : ℝ) : Prop :=
  ∃ Q, Feasible (select G (free M χ) χ) Q ∧ Q \ H ⊆ P ∧ mass w (crossing M χ)+gain ≤ mass w Q

private theorem nat_value (w : Edge n → ℕ) (M : Finset (Edge n)) : (value w M:ℝ)=mass w M := by
  simp [value,mass]

/-- Conditional on arbitrary fixed physical matchings and graph support, a
fresh fair vertex coloring supplies the desired crossing comparison except
with exponentially small probability in the optimum. The exceptional labels
of that comparison belong to the single original benchmark P. -/
theorem color_witness (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 0 < W) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ {n : ℕ} (G H M P : Finset (Edge n)) (w : Edge n → ℕ),
      Feasible H M → H ⊆ G → Feasible G P →
      (∀ e ∈ G, 1 ≤ w e ∧ w e ≤ W) →
      0 < mass w P → mass w M+ε*mass w P ≤ mass w P →
      productMean (fun _ => fair) (fun χ =>
        if Witness G H M P w χ (κ*mass w P) then (0:ℝ) else 1) ≤ Real.exp (-c*mass w P) := by
  classical
  obtain ⟨L,a,ha,short⟩ := short_improvement_lemma ε hε W hW
  let D := L+1
  let p := (1/2:ℝ)^D
  have hD : 0 < (D:ℝ) := by dsimp [D]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨p*a/2,p^2*a/(2*D),by positivity,by positivity,?_⟩
  intro n G H M P w hM hH hP hw hpos hgap
  have hnat := nat_value w P
  have hg : (value w M:ℝ)+ε*(value w P:ℝ) ≤ (value w P:ℝ) := by simp only [nat_value]; exact hgap
  obtain ⟨S,hcount,hcert,hdis⟩ := short n M P w (value w P) hM.2 hP.2
    (fun e he => hw e ((mem_union.mp he).elim (fun h => hH (hM.1 h)) (fun h => hP.1 h)))
    (le_refl _) hg
  rw [hnat] at hcount
  let choice (s : Finset (Fin n)) (hs : s ∈ S) : Pattern M P w s :=
    Classical.choice (pattern_of_ordered (hcert s hs).2.2)
  let req (s : Finset (Fin n)) := if hs : s ∈ S then (choice s hs).target else fun _ => false
  let add (s : Finset (Fin n)) := if hs : s ∈ S then (choice s hs).add else ∅
  have applySwitch (χ : Fin n → Bool) :
      ((hits S req χ).card:ℝ) ≥ (p*a/2)*mass w P → Witness G H M P w χ ((p*a/2)*mass w P) := by
    intro hnum
    let Z := hits S req χ
    have hZ {s} (hs : s ∈ Z) : s ∈ S := (mem_filter.mp hs).1
    have bit {s} (hs : s ∈ Z) {v} (hv : v ∈ s) : χ v=(choice s (hZ hs)).target v := by
      have matchbit : agrees s (req s) χ := (mem_filter.mp hs).2
      simpa only [req,dif_pos (hZ hs)] using matchbit v hv
    obtain ⟨Q,hf,horig,hg'⟩ := switch hM hH hP Z add χ
      (fun s hs t ht hne => hdis s (hZ hs) t (hZ ht) hne)
      (fun s hs => by simpa only [add,dif_pos (hZ hs)] using (choice s (hZ hs)).comparison)
      (fun s hs => by simpa only [add,dif_pos (hZ hs)] using (choice s (hZ hs)).contained)
      (fun s hs => (choice s (hZ hs)).closed)
      (fun s hs => by simpa only [add,dif_pos (hZ hs)] using (choice s (hZ hs)).improves)
      (by
        intro s hs e he
        have hl := (mem_filter.mp he).2
        have hr := ((choice s (hZ hs)).closed e (mem_filter.mp he).1).mp hl
        rw [bit hs hl,bit hs hr]
        exact (choice s (hZ hs)).cross_old e he)
      (by
        intro s hs e he
        rw [show add s=(choice s (hZ hs)).add from dif_pos (hZ hs)] at he
        have ends := (choice s (hZ hs)).contained e he
        rw [bit hs ends.1,bit hs ends.2]
        exact (choice s (hZ hs)).cross_add e he)
    refine ⟨Q,hf,horig,?_⟩
    have hcast : (value w (crossing M χ):ℝ) + Z.card ≤ (value w Q:ℝ) := by exact_mod_cast hg'
    rw [nat_value,nat_value] at hcast
    exact (add_le_add (le_refl _) hnum).trans hcast
  have active : (S.biUnion id).Nonempty := by
    have hn : 0 < (S.card:ℝ) := (mul_pos ha hpos).trans_le hcount
    have hn' : 0 < S.card := by exact_mod_cast hn
    obtain ⟨s,hs⟩ := card_pos.mp hn'
    let choice' := choice s hs
    have hne : choice'.add.Nonempty := by
      by_contra! h
      have hzero : value w choice'.add=0 := by simp [h,value]
      have h := choice'.improves; omega
    obtain ⟨e,he⟩ := hne
    exact ⟨e.lo,mem_biUnion.mpr ⟨s,hs,(choice'.contained e he).1⟩⟩
  have small (s) (hs : s ∈ S) : s.card ≤ D := (hcert s hs).1.trans (Nat.le_succ _)
  have hh := fair_cut_tail S req D small hdis active
  apply le_trans _ (hh.trans ?_)
  · apply product_mono
    intro χ
    have cnt := mul_le_mul_of_nonneg_left hcount hp.le
    by_cases hl : (p*a/2)*mass w P ≤ ((hits S req χ).card:ℝ)
    · rw [if_pos (applySwitch χ hl)]
      split <;> norm_num
    · have low : ((hits S req χ).card:ℝ) ≤ (1/2:ℝ)^D*S.card/2 := by
        change _ ≤ p*S.card/2; linarith
      rw [if_pos low]; split <;> norm_num
  · apply Real.exp_le_exp.mpr
    change -p^2*S.card/(2*(D:ℝ)) ≤ -(p^2*a/(2*D))*mass w P
    rw [div_le_iff₀ (by positivity : 0 < 2*(D:ℝ))]
    have eq : -(p^2*a/(2*D))*mass w P*(2*D) = -p^2*(a*mass w P) := by field_simp
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left hcount (sq_nonneg p)]

end MatchingPTAS.OuterCut
