import MatchingPTAS.ResourcePriceWork

/-! The root rule takes its required default whenever its vertex has no
incident synthetic edge, including on an arbitrary nonempty remote support. -/
namespace MatchingPTAS.Resources
open Finset Improvement LocalPatterns OuterCut Price PriceRound
variable {n k cap b : ℕ}

private theorem isolated_grid (B : Finset (Edge n)) (w : Edge n→ℕ) (W Q S M K : ℕ)
    (t : ℕ) (v : Fin n) (isolated : ∀e∈B,¬e.Incident v) :
    gridIter B w W Q S M K t v=0 := by
  have none : incidentEdges B v=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨inB,inc⟩:=mem_filter.mp he
    exact isolated e inB (inc.elim (fun h=>.inl h.symm) (fun h=>.inr h.symm))
  induction t with
  | zero=>rfl
  | succ t ih=>
    simp only [gridIter,gridStep,none,Finset.sum_empty,ih,zero_mul,mul_zero,add_zero,sub_zero,zero_sub]
    rw [max_eq_right (neg_nonpos.mpr (by positivity)),min_eq_right (by positivity)]

theorem priceAnswer_isolate (r : TestRecipe k b) (unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n))
    (T : Finset (Edge n)) (v : Fin n) (isolate : ∀e∈T,¬e.Incident v) (tau : 0≤r.tau) :
    priceAnswer r unit χ cs boxes rows v T=true := by
  classical
  let w:=retainedWeight (fun j : Fin k=>boxes[j.val]) unit
  let side:=markSide χ r.cut
  let F:=trimRows T r.newCutoff
  let H:=trimRows (physicalOld r cs boxes rows F) r.oldCutoff
  let bits:=r.seedBits.map (markSide χ)
  let M:=finiteOutput (edgeArray H) w r.seedLimit ∅ bits
  let B:=sampleView F M side
  have fs : F⊆T := filter_subset _ _
  have hs : H⊆T := (filter_subset _ _).trans ((physicalOld_subset r cs boxes rows F).trans fs)
  have me : M=seedOutput H w r.seedLimit ∅ bits := by
    dsimp only [M]
    rw [finiteOutput_eq,sparseOutput_eq _ _ _ _ ⟨empty_subset _,isMatching_empty⟩]
    have arr : (edgeArray H).toFinset=H := by ext e;simp
    rw [arr]
  have ms : M⊆T := by rw [me];exact (output_feasible_mono H w _ _ ⟨empty_subset _,isMatching_empty⟩ _).1.1.trans hs
  have bs : B⊆T := (filter_subset _ _).trans fs
  have allow : allowedEndpoint M side v=true :=
    (allowedEndpoint_eq _ _ _).mpr (mem_filter.mpr ⟨mem_univ _,fun e he inc=>(isolate e (ms he) inc).elim⟩)
  have zero:=isolated_grid B w r.priceLimit r.common r.step r.reg r.penalty r.iterations v (fun e he=>isolate e (bs he))
  change (allowedEndpoint M side v && decide ((gridIter B w r.priceLimit r.common r.step r.reg r.penalty r.iterations v:ℚ)/_≤_))=true
  rw [allow,zero]
  simp only [Bool.true_and,decide_eq_true_eq,Int.cast_zero,zero_div,le_min_iff]
  exact ⟨Nat.cast_nonneg _, mul_nonneg (Nat.cast_nonneg _) tau⟩

end MatchingPTAS.Resources
