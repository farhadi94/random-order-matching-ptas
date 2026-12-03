import MatchingPTAS.SamplingNumberedSlot

/-! The numbered price test, with its actual continuation, over the same
initial labels, chronological stages and physical hash as acquisition. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Acquisition SamplingDriver Concentration EndpointSample Resources PriceRound Real
open scoped NNReal Classical
variable {n m u v W O I D b cap : ℕ}

theorem numbered_acquisition (R d : ℕ) (p₀ : ℝ≥0) (hp₀ : 0<p₀) (hp₁ : p₀≤1) (F : ℝ) (hF : 0<F)
    (γ : ℚ) (hγ : 0<γ) (tiny : γ≤1/16) (rare : (p₀:ℝ)≤(γ:ℝ)/16) :
    ∃(g : Design)(B : ℝ)(pow : ℕ), 0<B ∧ DesignValid g F γ ∧
    ∀ {n m u v W O I D b cap ℓ : ℕ} (e : Labels n m u v) (G : GraphInput n)
    (Pcard : Finset (Edge n)), Feasible G.edges Pcard → (∀Q,Feasible G.edges Q→Q.card≤Pcard.card) →
    e.J⊆G.edges → (u:ℝ)≤F*Pcard.card → 1+(n:ℝ)≤exp ℓ → B*(1+ℓ)^pow≤Pcard.card →
    ∀(rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ), (∀z w Q,rule z w Q=0 ∨ rule z w Q=1) → (∀z w,rule z w ∅=1) →
    ∀(w : Edge n→ℕ)(bounds : ∀f∈G.edges,1≤w f ∧ w f≤W)(hW : 0<W)
    (P : Finset (Edge n))(ε κ τ C ξ : ℝ)(T : ℕ→ℕ)(encode : Test W τ→Fin D)(o : Fin O)(i : Fin I)(p : Test W τ),
    3*(γ:ℝ)≤(1/33:ℝ)*gridFraction W τ/4 →
    let r:=Pcard.card
    let count:=g.stages n
    let scale:=g.archiveFactor (2*F)
    let X:=fun z=>g.test e R d G.edges r z (rule z)
    let z:=fun (a : Fin m→Bool) j=>a (e.code (e.marker j))
    let y:=fun (a : Fin m→Bool) j=>a (e.code (e.candidate j))
    let input:=fun a (t : (X (z a)).Tape count 0)=>(g.data e R d G.edges r (y a) (z a) (rule (z a)) t).input count
    let E:=physicalFailure G w bounds P ε κ τ (1/33) C ξ hW T encode (.inr (.inr (.inr (o,i,p))))
    ∀ (next : (a : Fin m→Bool)→(X (z a)).Tape count 0→(Edge n→Bool)→PMF (SampledRun n (O*(I+1)*D) cap b G)),
    (∀a t h (run : SampledRun n (O*(I+1)*D) cap b G),run∈(next a t h).support→ run.stopped=false →
      (rawSelected (input a t) h).card<scale*r+1 →
      let s:=SampledRun.series (O:=O) (I:=I) (D:=D) run w bounds o.val
      e.J=(s.J i.val).filter (fun f=>publicTest (s.data hW i.val) τ p f) ∧
      e.F R d (z a) (rule (z a))=boolSet (vertexTest (s.data hW i.val) τ p (testPrices s hW τ T i.val)) ∧
      returned (scale*n+1) (input a t) h⊆UnknownLength.edgeSet (s.eligibleSlot hW τ i.val p (assigned o i.val I (encode p))) ∧
      (r:ℝ)≤run.scale) →
    ∃(valid : ∀a i,0≤(X (z a)).cfg.size i),
    productMean (fun _ : Fin m=>sampleCoin p₀ hp₁) (fun a=>(X (z a)).tapeMean count 0 (fun t=>
       hashThen (X (z a)).cfg count (input a t) (valid a) (next a t) E))≤exp (-(ℓ:ℝ)) := by
  obtain ⟨g,B,pow,hB,geometry,law⟩:=confidence_acquisition R d p₀ hp₀ hp₁ F hF γ hγ tiny rare
  refine ⟨g,B,pow,hB,geometry,?_⟩
  intro n m u v W O I D b cap ℓ e G Pcard feasible best sub sparse logN rank rule binary iso w bounds hW P ε κ τ C ξ T encode o i p cal
  intro r count scale X z y input E next route
  have geo:=g.geometry n ((by norm_num : (1:ℚ)≤2).trans geometry.base) geometry.rho geometry.exponent
  have pos (a j) : 0≤(X (z a)).cfg.size j :=
    (mul_pos (div_pos geometry.amount (zero_lt_one.trans_le (geo.1 0))) (pow_pos (zero_lt_one.trans geometry.ratio) _)).le
  refine ⟨pos,?_⟩
  apply le_trans _ (law e G.edges Pcard feasible best sub sparse logN rank rule binary iso)
  unfold designRisk
  apply product_mono
  intro a
  apply (X (z a)).tape_mono
  intro t
  exact numbered_suffix _ count (input a t) (pos a) e.J (e.F R d (z a) (rule (z a))) (scale*n+1) (scale*r+1) r γ
    G w bounds hW P ε κ τ C ξ T encode o i p (next a t) cal hγ.le (route a t)

end MatchingPTAS.CausalCall
