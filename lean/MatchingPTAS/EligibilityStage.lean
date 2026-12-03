import MatchingPTAS.SamplingStageConfidence
import MatchingPTAS.ObservedStage

/-! Simultaneous estimation on a degree-capped pair of graphs. The error
compares the physically observed signed estimator with the actual sum of
the squared eligibility scores over the candidate neighbors. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns

def rootedSquare (P : Polynomial ℚ) (r K : ℕ) (rule : Fin n → Finset (Edge n) → ℚ)
    (v : Fin n) (H : Finset (Edge n)) : ℚ :=
  rawScore P (fun T => rule v (view T v r)) K H ^ 2

theorem rootedSquare_local (P : Polynomial ℚ) (r K : ℕ) (rule : Fin n → Finset (Edge n) → ℚ) (w : Fin n) (H) :
    rootedSquare P r K rule w (view H w (r+2))=rootedSquare P r K rule w H :=
  congrArg (fun x : ℚ => x^2) (rawScore_locality H w r K P (rule w))

theorem eligibility_stage_confidence (P : Polynomial ℚ) (r K j h : ℕ) {A : ℚ} (hA : 0<A)
    {E c : ℝ} (hE : 0<E) (hc : 0<c) :
    ∃ (D M N₀ : ℕ) (b : ℝ) (s : ℕ), 8≤M ∧ 0<b ∧
      ∀ {n m N ℓ : ℕ} (rank : ℝ), N₀≤N → 0<ℓ → b*(1+ℓ)^s≤rank →
      let t := dyadicCutoff M N
      let q := 1/(t:ℚ)
      ∀ (H J : Finset (Edge n)) (_ : Disjoint H J) (_ : 0<(H∪J).card)
        (_ : ((H∪J).card:ℝ) ≤ E*rank*N) (_ : ∀ w,(incident H w).card≤t)
        (_ : ∀ v,(incident J v).card≤N) (_ : ∀ v,(neighbors J v).card≤N)
        (code : Edge n ↪ Fin m) (rule : Fin n → Finset (Edge n) → ℚ) (_ : ∀ v Q, |rule v Q|≤1)
        (weight : Fin n → ℝ) (_ : ∀ v, 0≤weight v ∧ weight v ≤ c*(1+ℓ)^h)
        (_ : ∑ v,(weight v-1)^2 ≤ E*rank),
        ∃ (hn : 0≤q) (hab : q+q≤1),
          let f := rootedSquare P r K rule
          let g := fun v => ∑ e ∈ incident J v, f (opposite e v) H
          let Z := fun v z => observedNeighborEstimate (stageReference H code z) (stageCandidate J code z) v (r+2) D f q q
          productMean (fun _ : Fin m => phaseLaw q q hn hn hab)
            (fun z => if rank/(N:ℝ)^j ≤ eventWeight weight (fun v z => decide ((N:ℚ)/(A*t) ≤ |Z v z-g v|)) z then 1 else 0)
            ≤ (1+2*n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨D,C,hC,coefficients⟩ := neighbor_coefficients P r K
  obtain ⟨M,N₀,b,s,hM,hb,confidence⟩ := scale_error_weight (r+2) D j h hC hA hE hc
  refine ⟨D,M,N₀,b,s,hM,hb,?_⟩
  intro n m N ℓ rank start hl gate t q H J disjoint nonempty edges hd cd cn code rule binary weight hw hs
  let f := rootedSquare P r K rule
  let c := fun (v : Fin n) (i : NeighborTerm H J v (r+2) D) => coeff (f (opposite i.val.1 v)) i.val.2
  have witness v := coefficients H J v rule binary
  have loc := rootedSquare_local P r K rule
  obtain ⟨hn,hab,tail⟩ := confidence rank start hl gate H J disjoint nonempty edges hd cd cn code c (fun v => (witness v).1) weight hw hs
  refine ⟨hn,hab,?_⟩
  let w := fun v (i : NeighborTerm H J v (r+2) D) => c v i / (q^(tagSupport code i).card*q)
  let test := fun v (x : ℚ) => decide ((N:ℚ)/(A*t) ≤ |x-∑ i,c v i|)
  have eq v z : stageEvent H J (r+2) D code w test v z =
      decide ((N:ℚ)/(A*t) ≤ |observedNeighborEstimate (stageReference H code z) (stageCandidate J code z) v (r+2) D f q q -
        ∑ e ∈ incident J v,f (opposite e v) H|) := by
    have observed := estimate_on_observations H J v (r+2) D code z q q f loc
    change decide (_ ≤ |termSum (w v) (tagSupport code) (tagCandidate code) z - ∑ i,c v i|) = _
    rw [show termSum (w v) (tagSupport code) (tagCandidate code) z = _ from observed,
      show ∑ i,c v i = _ from (witness v).2]
    rfl
  have eqfun := funext (fun v => funext (eq v))
  let μ := fun _ : Fin m => phaseLaw q q hn hn hab
  let err := fun v z => decide ((N:ℚ)/(A*t) ≤ |observedNeighborEstimate (stageReference H code z)
    (stageCandidate J code z) v (r+2) D f q q - ∑ e ∈ incident J v,f (opposite e v) H|)
  change stageEvent H J (r+2) D code w test = err at eqfun
  change productMean μ (fun z => if rank/(N:ℝ)^j ≤ eventWeight weight err z then 1 else 0) ≤ _
  rw [← eqfun]
  exact tail

end MatchingPTAS.Concentration
