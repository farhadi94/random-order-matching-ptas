import MatchingPTAS.CausalPhysicalExposure
import MatchingPTAS.CausalRichRisk
import MatchingPTAS.AcquisitionGeometry

/-! A quantified bound for the one physical price call, including its
original-record suffix and an arbitrary terminal event. The remaining
hypothesis is a deterministic implication solely on supported marked paths. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources EndpointSample SamplingDriver Acquisition Concentration Sampling
open scoped Classical NNReal
variable {n k cap b m u v : ℕ} {T : Type}

theorem physical_design_risk (G : GraphInput n) (cfg : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (D : ℕ) (id : Edge n ≃ Fin m) (tab : Fin m→EdgeTicket k D) (g j : Fin k) (s : Position n k cap b)
    (ready : consumed G s) (before : blank j.val s.1) (q : ℚ) (ok : 0≤q ∧ q≤1)
    (p : ℝ≥0) (hp : p≤1) (cast : (q:ℝ)=(p:ℝ)) (rate : cfg.originalRate g=q)
    (A : Design) (e : Labels n m u v) (R d r : ℕ) (γ : ℚ) (F : ℝ)
    (rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ)
    (finish : (Fin m→Fin (D+2)→Bool)→Position n k cap b→PMF T) (E : Set T) :
    let N:=A.stages n
    let digits:=fun i=>dyadicCutoff A.par.exponent (A.level n i)
    let C:=A.archiveFactor (2*F)
    let z:=fun (a : Fin m→Bool) h=>a (e.code (e.marker h))
    let y:=fun (a : Fin m→Bool) h=>a (e.code (e.candidate h))
    let X:=fun a=>A.test e R d G.edges r (z a) (rule (z a))
    let input:=fun a (t : (X a).Tape N 0)=>(A.data e R d G.edges r (y a) (z a) (rule (z a)) t).input N
    let mask:=fun a=>e.F R d (z a) (rule (z a))
    let hist:=fun a t=>datedBody (X a) cfg guard D id.toEmbedding tab g s N a t
    let col:=dates D m (cfg.prefixRates j)
    (∀i,i<N→2≤digits i)→(∀i,i<N→cfg.referenceRate g i=1/(digits i:ℚ)) →
    (∀i,0≤A.size n i)→N≤D→(∀l,l≤N→cfg.prefixRates j l=∑i∈Finset.range l,A.size n i) →
    (∀a t,∀v∈col.support,
        let hash:=stampedBits D id ⟨N,(run (X a).cfg (input a t).training N).stamp⟩ v
        suffixSafe (input a t) (mask a) (C*n+1) (C*r+1) ((benchmark e.J (mask a):ℚ)/33-3*γ*r) hash →
        ∀st∈(hist a t).support,∀terminal∈(finish v st).support,terminal∉E) →
    ((col.bind (fun v=>(physicalRequests cfg guard D id.toEmbedding (patchField tab j v)
       (trainRequests g q digits N) s).bind (finish v))).toOuterMeasure E).toReal≤designRisk A e R d G.edges r γ p hp F rule := by
  intro N digits C z y X input mask hist col large rates nonneg bounded cumulative clean
  have pos (a : Fin m→Bool) (i : ℕ) : 0<(X a).digits i:=by change 0<2^_;positivity
  have size (a : Fin m→Bool) (i : ℕ) : 0≤(X a).cfg.size i:=nonneg i
  obtain ⟨next,eq,lift⟩:=physical_exposure G cfg guard D id tab g j s ready before q ok p hp cast rate
      digits N X (fun _=>rfl) pos large rates input size bounded (fun _=>cumulative) finish
  rw [eq,exposure_event]
  apply rich_design_risk A e R d G.edges r γ p hp F rule E size next
  intro a t h hh safe terminal ht
  obtain ⟨v,hv,same,st,stGood,rest⟩:=lift a t h hh terminal ht
  exact clean a t v hv (same.symm ▸ safe) st stGood terminal rest

end MatchingPTAS.CausalCall
