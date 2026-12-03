import MatchingPTAS.OuterCutSeed

/-! One fresh seed tape and cut furnish a certificate that is independent
of the subsequent acquisitions. Their failures can be counted on the
actual outer history without conditioning on future archive success. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset OuterCut PriceRound Improvement Concentration
open scoped Classical
variable {n : ℕ}

def outerReady (G H M P : Finset (Edge n)) (w : Edge n→ ℕ) (χ : Fin n→ Bool) (ε κ : ℝ) :=
  Feasible H M ∧ opt H w≤mass w M+(κ/4)*mass w P ∧
    (opt H w<(1-ε)*mass w P →  Witness G H M P w χ (κ*mass w P))

private theorem tape_plus (T : ℕ) (f : List (Fin n→ Bool)→ ℝ) (x : ℝ) :
    tapeMean T (fun z=>f z+x)=tapeMean T f+x := by
  induction T generalizing f with
  | zero=>rfl
  | succ t ih=>
    simp only [tapeMean]
    simp_rw [ih]
    rw [product_add,fair_const]

private theorem valMass (w : Edge n→ ℕ) (B : Finset (Edge n)) : (value w B:ℝ)=mass w B := by simp [value,mass]

theorem outer_ready_probability (ε : ℝ) (hε : 0<ε) (W : ℕ) (hW : 0<W) :
    ∃κ c : ℝ,0<κ ∧ 0<c ∧ ∀d : ℕ,∃L T : ℕ,∃b : ℝ,0<b ∧
    ∀{n : ℕ} (G H B P : Finset (Edge n)) (w : Edge n→ ℕ),
      B⊆H →  H⊆G →  Feasible G P →  mass w P=opt G w →
      (∀e∈G,1≤w e ∧ w e≤W) →  (∀v,(closedNeighborhood B v).card≤d+1) →
      0<mass w P →  opt H w≤opt B w+(κ/8)*mass w P →
      tapeMean T (fun zs=>productMean (fun _=>fair) (fun χ=>
       if outerReady G H (seedOutput B w L ∅ zs) P w χ ε κ then (0:ℝ) else 1))
        ≤ T*Real.exp (-b*mass w P)+Real.exp (-c*mass w P) := by
  obtain ⟨κ,c,hκ,hc,cut⟩:=color_witness ε hε W hW
  refine ⟨κ,c,hκ,hc,?_⟩
  intro d
  obtain ⟨L,T,b,hb,seed⟩:=local_seed (κ/8) (by positivity) W d hW
  refine ⟨L,T,b,hb,?_⟩
  intro n G H B P w inside valid hp best weights degree pos accurate
  let A:=optimumMatching B (fun e=>(w e:ℚ))
  let M:=fun z=>seedOutput B w L ∅ z
  let badSeed:=fun zs=>if (value w (M zs):ℝ)+(κ/8)*(value w P:ℝ)<value w A then (1:ℝ) else 0
  let γ:=Real.exp (-c*mass w P)
  have aF:= (optimumMatching_spec B (fun e=>(w e:ℚ))).1
  have aVal : mass w A=opt B w := rfl
  have hO : 0<value w P := by have h' : 0<(value w P:ℝ) := (valMass w P).symm ▸ pos;exact_mod_cast h'
  have le : value w A≤value w P := by
    have h:=mass_le_opt G A w ⟨aF.1.trans (inside.trans valid),aF.2⟩
    rw [←best,←valMass,←valMass] at h;exact_mod_cast h
  have hSeed:=seed n B A w (value w P) degree aF (fun e he=>weights e (valid (inside he))) hO le
  have point (zs : List (Fin n→ Bool)) :
      productMean (fun _=>fair) (fun χ=>if outerReady G H (M zs) P w χ ε κ then (0:ℝ) else 1)
       ≤ badSeed zs+γ := by
    have hf:= (output_feasible_mono B w L ∅ ⟨empty_subset _,isMatching_empty⟩ zs).1
    have feasible : Feasible H (M zs) := ⟨hf.1.trans inside,hf.2⟩
    by_cases bad : (value w (M zs):ℝ)+(κ/8)*(value w P:ℝ)<value w A
    · rw [show badSeed zs=1 from if_pos bad]
      have ub : productMean (fun _ : Fin n=>fair) (fun χ=>if outerReady G H (M zs) P w χ ε κ then (0:ℝ) else 1)≤1 := by
        calc
          _ ≤ productMean (fun _ : Fin n=>fair) (fun _=>(1:ℝ)) := by
            apply product_mono;intro χ;split <;> norm_num
          _ = 1 := fair_const n 1
      exact ub.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · rw [show badSeed zs=0 from if_neg bad,zero_add]
      have seedOK:=le_of_not_gt bad
      simp only [valMass,aVal] at seedOK
      have near : opt H w≤mass w (M zs)+(κ/4)*mass w P := by linarith only [accurate,seedOK]
      by_cases gap : opt H w<(1-ε)*mass w P
      · have gap' : mass w (M zs)+ε*mass w P≤mass w P := by linarith only [gap,mass_le_opt H (M zs) w feasible]
        apply le_trans _ (cut G H (M zs) P w feasible valid hp weights pos gap')
        apply product_mono;intro χ
        by_cases win : Witness G H (M zs) P w χ (κ*mass w P) <;> simp [outerReady,feasible,near,gap,win]
      · have ready (χ) : outerReady G H (M zs) P w χ ε κ := ⟨feasible,near,fun h=>(gap h).elim⟩
        simp only [ready,if_true,fair_const];exact Real.exp_nonneg _
  have bound:=tape_mono T _ _ point
  rw [tape_plus] at bound
  exact bound.trans (add_le_add (by simpa only [badSeed,M,←valMass] using hSeed) (le_refl _))

end MatchingPTAS.CausalCall
