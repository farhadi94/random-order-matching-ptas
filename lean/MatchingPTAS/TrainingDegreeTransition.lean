import MatchingPTAS.ThirdWindow
import MatchingPTAS.TrainingGraphBudget

/-! Inductive transition for the physical post-test graph, including an empty
candidate set. All constants are fixed before the vertex set or the graph
is known. The only distributional inputs are this interval's two clock lengths. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
open scoped Classical

def edgeIndex (J : Finset (Edge n)) : Fin J.card ↪ Edge n :=
  (Fintype.equivFinOfCardEq (show Fintype.card ↥J=J.card by simp)).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem edgeIndex_graph (J : Finset (Edge n)) : univ.map (edgeIndex J)=J := by
  classical
  let a := Fintype.equivFinOfCardEq (show Fintype.card ↥J=J.card by simp)
  ext f
  constructor
  · intro hf; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hf
    exact (a.symm i).property
  · intro hf
    apply Finset.mem_map.mpr
    refine ⟨a ⟨f,hf⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (a.symm_apply_apply ⟨f,hf⟩)

theorem degree_transition (j h : ℕ) {E c : ℝ} (hE : 0<E) (hc : 0<c) :
    ∃ (N₀ : ℕ) (b : ℝ) (s : ℕ), 0<b ∧ ∀ {n m M N N' ℓ : ℕ} {r D d : ℝ},
      8≤M → N₀≤N → (2^M)^6≤N → 0<ℓ → b*(1+ℓ)^s≤r → 0<D → 3*D/4≤d → N/4≤d → d≤N → N/4≤D →
      0<N' → N'≤N → d≤((N'/2:ℕ):ℝ) →
      ∀ (J : Finset (Edge n)) (_ : (J.card:ℝ)≤E*r*N) (code : Edge n ↪ Fin m) (Z : Finset (Fin n))
        (_ : ∀ f∈J, f.lo∈Z ∨ f.hi∈Z) (_ : (Z.card:ℝ)≤2*r)
        (w : Fin n → ℝ) (_ : ∀ v,1≤w v ∧ w v≤c*(1+ℓ)^h) (_ : ∑ v,(w v-1)^2≤E*r),
        let e := edgeIndex J
        let q := 1/(dyadicCutoff M N:ℚ)
        let t := (q:ℝ)*D/2
        ∀ {T : Type} (rest : Fin m → Finset T) (_ : ∀ i,(rest i).Nonempty) (phase : Fin m → T → Option Bool)
          (_ : ∀ i,((rest i).filter (fun x => phase i x=some true)).card=0)
          (_ : ∀ i,(((rest i).filter (fun x => phase i x=some false)).card:ℝ)=(q:ℝ)*(rest i).card),
          let z := fun (ω : Fin m → T) i => phase (code (e i)) (ω (code (e i)))
          (∑ ω∈Fintype.piFinset rest, if ¬GraphBudget (physicalNext e (z ω) t) w N' j r ∨
            r/(N:ℝ)^j ≤ (((lowVertices J D).filter (fun v => t < ((incident (thirdObserved e (z ω)) v).card:ℝ))).card:ℝ)
            then (1:ℝ) else 0)/(Fintype.piFinset rest).card ≤ 2*(1+n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨N₀,b,s,hb,step⟩ := third_window_confidence j h hE hc
  refine ⟨N₀,b,s,hb,?_⟩
  intro n m M N N' ℓ r D d hM enough grid hl gate Dp Dd nd du DN n'p down cut J size code Z cov zcap w hw sq e q t T rest ok phase first second z
  have dd : 0≤d := by linarith
  have rp : 0<r := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^s) gate
  have np : 0<(N:ℝ) := by exact_mod_cast n'p.trans_le down
  have xp : 0<r/(N:ℝ)^j := by positivity
  have image : univ.map e=J := edgeIndex_graph J
  have cover (i) : (e i).lo∈Z ∨ (e i).hi∈Z := by
    apply cov
    exact (congrArg (fun A => e i ∈ A) image).mp (Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have propagate (a : Fin J.card → Option Bool)
      (hs : residualCharge (physicalNext e a t) w d<r/(N:ℝ)^j) :
      GraphBudget (physicalNext e a t) w N' j r := by
    apply next_budget e a (fun v => (hw v).1) Z cover zcap dd cut n'p down
    rw [← high_charge_physical]
    exact hs.le
  by_cases jp : 0<J.card
  · have H := step hM enough grid hl gate Dp Dd nd du DN e jp size code w
      (fun v => ⟨zero_le_one.trans (hw v).1,(hw v).2⟩) sq rest ok phase first second
    dsimp only at H
    rw [image] at H
    apply le_trans _ H
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum; intro ω _
    split_ifs with bad both <;> try norm_num
    apply both
    rcases bad with left|right
    · exact Or.inl (le_of_not_gt (fun h => left (propagate (z ω) h)))
    · exact Or.inr right
  · have nil := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos jp)
    have empty (a : Fin J.card → Option Bool) : physicalNext e a t=∅ := by
      have base : univ.map e=∅ := image.trans nil
      unfold physicalNext
      simp only [base,filter_empty]
    have good ω : GraphBudget (physicalNext e (z ω) t) w N' j r := by
      rw [empty];constructor
      · simp; positivity
      · simp [highVertices,incident];exact rp.le
    have low : lowVertices J D=∅ := by simp [lowVertices,nil,incident]
    simp [good,low,not_le.mpr xp]
    positivity

end MatchingPTAS.Concentration
