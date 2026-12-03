import MatchingPTAS.CausalDatedWitness
import MatchingPTAS.CausalDeferColumn
import MatchingPTAS.CausalDefaultContinuation

/-! One conditional physical price call, from the earlier full frame through
original marking, all training stages and its independently stamped suffix.
The remaining program can depend on every original field and observed row. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources EndpointSample SamplingDriver Acquisition ClockHistory Concentration
open scoped Classical NNReal
variable {n k cap b m : ℕ} {T : Type}

def trainRequests (g : Fin k) (q : ℚ) (t : ℕ→ℕ) (N : ℕ) :=
  [(.mark g,.random q)]++groupStages g t N 0

theorem train_cold (g : Fin k) (q : ℚ) (t : ℕ→ℕ) (N : ℕ) :
    ∀w∈(trainRequests g q t N).map Prod.fst,freezer w=none := by
  have no (i l : ℕ) : ∀w∈(groupStages g t l i).map Prod.fst,freezer w=none:=by
    induction l generalizing i with
    | zero=>simp [groupStages]
    | succ l ih=>
      intro w hw
      simp only [groupStages,List.map_append,List.mem_append] at hw
      rcases hw with (first|close)|later
      · simp [stageRequests] at first
        rcases first with rfl|rfl|rfl <;> rfl
      · simp at close;subst w;rfl
      · exact ih _ _ later
  intro w hw
  simp [trainRequests] at hw
  rcases hw with rfl|later
  · rfl
  · obtain ⟨u,hu⟩:=later
    exact no 0 N w (List.mem_map.mpr ⟨(w,u),hu,rfl⟩)

def datedBody (X : TrainingTest n m) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (D : ℕ) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (s : Position n k cap b)
    (N : ℕ) (a : Fin m→Bool) (d : X.Tape N 0) : PMF (Position n k cap b) :=
  (givenMark c guard D id tab g s a).bind (givenTape X c guard D id tab g N 0 d)

theorem physical_exposure (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ≃ Fin m) (tab : Fin m→EdgeTicket k D) (g j : Fin k) (s : Position n k cap b) (valid : consumed G s)
    (before : blank j.val s.1) (q : ℚ) (ok : 0≤q ∧ q≤1) (p : ℝ≥0) (hp : p≤1)
    (cast : (q:ℝ)=(p:ℝ)) (rate : c.originalRate g=q)
    (t : ℕ→ℕ) (N : ℕ) (X : (Fin m→Bool)→TrainingTest n m) (same : ∀a,(X a).digits=t)
    (pos : ∀a i,0<(X a).digits i) (large : ∀i,i<N→2≤t i) (rates : ∀i,i<N→c.referenceRate g i=1/(t i:ℚ))
    (input : (a : Fin m→Bool)→(X a).Tape N 0→Input n) (nonneg : ∀a i,0≤(X a).cfg.size i) (bounded : N≤D)
    (cumulative : ∀a l,l≤N→c.prefixRates j l=∑i∈Finset.range l,(X a).cfg.size i)
    (finish : (Fin m→Fin (D+2)→Bool)→Position n k cap b→PMF T) :
    let col:=dates D m (c.prefixRates j)
    let actual:=col.bind (fun v=>(physicalRequests c guard D id.toEmbedding (patchField tab j v)
      (trainRequests g q t N) s).bind (finish v))
    let history:=fun a d=>datedBody (X a) c guard D id.toEmbedding tab g s N a d
    ∃next : (a : Fin m→Bool)→(X a).Tape N 0→(Edge n→Bool)→PMF T,
      actual=exposureLaw p hp X N pos input nonneg next ∧
      ∀a d z,z∈(coinLaw (arrivalBias (X a).cfg N (input a d).training) (visible_rate_valid _ _ _ (nonneg a))).support →
      ∀out∈(next a d z).support,∃v∈col.support,
        stampedBits D id ⟨N,(run (X a).cfg (input a d).training N).stamp⟩ v=z ∧
        ∃y∈(history a d).support,out∈(finish v y).support := by
  intro col actual history
  let μ:=independentFields (fun _ : Fin m=>sampleCoin p hp)
  let train:=trainRequests g q t N
  let body:=physicalRequests c guard D id.toEmbedding tab train s
  have independent (v : Fin m→Fin (D+2)→Bool) :
      physicalRequests c guard D id.toEmbedding (patchField tab j v) train s=body:=by
    apply cutoff_past_law c guard D j.val id.toEmbedding _ _ _ train _ _ before
    · intro e u hu
      have ne : u≠j:=by rintro rfl;omega
      simp [patchField,transposeTable,Function.update_of_ne ne]
    · intro w h u _;rw [train_cold g q t N w h];simp
  let future (a : Fin m→Bool) (d : (X a).Tape N 0) (v : Fin m→Fin (D+2)→Bool) :=
    (history a d).bind (finish v)
  have hash (a : Fin m→Bool) (d : (X a).Tape N 0) :=
    conditional_hash D id (c.prefixRates j) (X a).cfg N (input a d) (nonneg a) bounded (cumulative a) (future a d)
  choose next law lifting using hash
  refine ⟨next,?_,?_⟩
  · have cal : body=μ.bind (fun a=>(trainingTapeLaw (X a) (pos a) N 0).bind (history a)):=
      marked_training G c guard D id.toEmbedding tab g s valid q ok p hp cast rate t N X same pos large rates
    change col.bind (fun v=>(physicalRequests c guard D id.toEmbedding (patchField tab j v) train s).bind (finish v))=_
    simp only [independent]
    rw [PMF.bind_comm col body,cal,PMF.bind_bind]
    unfold exposureLaw
    congr 1;funext a
    rw [PMF.bind_bind];congr 1;funext d
    rw [law a d]
    exact PMF.bind_comm _ _ _
  · intro a d z hz out hx
    obtain ⟨v,hv,eq,rest⟩:=lifting a d z hz out hx
    exact ⟨v,hv,eq,(PMF.mem_support_bind_iff _ _ _).mp rest⟩

end MatchingPTAS.CausalCall
