import MatchingPTAS.CausalStageMask
import MatchingPTAS.DisjointSamples
import MatchingPTAS.CausalCallCoordinates
import MatchingPTAS.CausalOuterLottery
import MatchingPTAS.CausalColumnIndependence

/-! Replay on older stored original records and the actual next arrivals
are observed on disjoint coordinates. One shared vector of label marks
generates their joint law even for a continuation depending on both. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration PrefixOrders
open scoped Classical
variable {n m : ℕ}

def subsetIndices (S : Finset (Fin m)) : Fin S.card ↪ Fin m :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (·∈S))

theorem subset_range (S : Finset (Fin m)) (i : Fin m) (hi : i∈S) : ∃j, subsetIndices S j=i := by
  refine ⟨S.equivFin ⟨i,hi⟩,?_⟩
  change (S.equivFin.symm (S.equivFin ⟨i,hi⟩)).val=i
  simp

theorem two_disjoint_reads {A : Type} [Fintype A] (μ : PMF A) (dummy : A) (P Q : Finset (Fin m))
    (sep : Disjoint P Q) (f : (Fin m→A)→(Fin m→A)→ℝ)
    (first : ∀x y z,(∀i∈P,x i=y i) → f x z=f y z)
    (second : ∀x y z,(∀i∈Q,y i=z i) → f x y=f x z) :
    productMean (fun _ : Fin m=>μ) (fun x=>productMean (fun _ : Fin m=>μ) (f x))=
      productMean (fun _ : Fin m=>μ) (fun x=>f x x) := by
  let l:=subsetIndices P
  let r:=subsetIndices Q
  let F (x : Fin P.card→A) (y : Fin Q.card→A):=f (pad l x dummy) (pad r y dummy)
  have fix (U : Finset (Fin m)) (x : Fin m→A) : ∀i∈U,x i=pad (subsetIndices U) (fun j=>x (subsetIndices U j)) dummy i := by
    intro i hi;obtain ⟨j,rfl⟩:=subset_range U i hi
    exact (pad_read (subsetIndices U) (fun i=>x (subsetIndices U i)) dummy j).symm
  have agree (x y : Fin m→A) : f x y=F (fun i=>x (l i)) (fun i=>y (r i)) :=
    (first _ _ _ (fix P x)).trans (second _ _ _ (fix Q y))
  have apart (i j) : l i≠r j:=by
    intro eq
    have left : l i∈P:=(P.equivFin.symm i).property
    have right : r j∈Q:=(Q.equivFin.symm j).property
    exact disjoint_left.mp sep (eq ▸ left) right
  have inner (x : Fin m→A) : productMean (fun _ : Fin m=>μ) (f x)=
      productMean (fun _ : Fin Q.card=>μ) (F (fun i=>x (l i))) := by
    rw [←coordinate_projection (fun _ : Fin m=>μ) r (F (fun i=>x (l i)))]
    congr 1;funext y;exact agree x y
  simp_rw [inner]
  calc
    _=productMean (fun _ : Fin P.card=>μ) (fun x=>productMean (fun _ : Fin Q.card=>μ) (F x)) :=
       coordinate_projection (fun _ : Fin m=>μ) l (fun x=>productMean (fun _ : Fin Q.card=>μ) (F x))
    _=productMean (fun _ : Fin m=>μ) (fun x=>F (fun i=>x (l i)) (fun j=>x (r j))) :=
       (disjoint_samples (fun _ : Fin m=>μ) l r apart F).symm
    _=_:=by congr 1;funext x;exact (agree x x).symm

theorem field_mean {A : Type} [Fintype A] (p : Fin m→PMF A) (f : (Fin m→A)→ℝ) :
    oneMean (independentFields p) f=productMean p f := by
  simp only [oneMean,productMean_explicit,fields_mass]

theorem label_replay (q : ℚ) (old : List (Record n)) (id : Edge n ↪ Fin m) (simple : (old.map Record.edge).Nodup) :
    (independentFields (fun _ : Fin m=>Resources.coin q)).map (fun z=>(old.filter (fun x=>z (id x.edge))).reverse)=
      replayCoins q old := by
  apply PMF.ext;intro xs
  rw [←ENNReal.ofReal_toReal ((PMF.map _ _).apply_ne_top xs),←ENNReal.ofReal_toReal ((replayCoins q old).apply_ne_top xs)]
  congr 1
  rw [fields_atom,replay_atom q old id simple xs]
  congr 1;funext z;by_cases h : (old.filter (fun x=>z (id x.edge))).reverse=xs <;> simp [h]

theorem replay_and_arrivals {S : Type} (E : Set S) (q : ℚ) (old : List (Record n)) (U : Finset (Record n))
    (id : Edge n ↪ Fin m) (simple : (old.map Record.edge).Nodup)
    (apart : ∀x∈old,∀y∈U,x.edge≠y.edge) (future : List (Record n)→Finset (Record n)→PMF S) :
    let μ:=Resources.coin q
    let seen:=fun (z : Fin m→Bool)=>(old.filter (fun x=>z (id x.edge))).reverse
    let incoming:=fun z=>markedSubset (fun (x : Record n)=>id x.edge) U z
    productMean (fun _ : Fin m=>μ) (fun z=>
      (((replayCoins q old).bind (fun xs=>future xs (incoming z))).toOuterMeasure E).toReal) =
    productMean (fun _ : Fin m=>μ) (fun z=>((future (seen z) (incoming z)).toOuterMeasure E).toReal) := by
  intro μ seen incoming
  let ids:=fun (x : Record n)=>id x.edge
  let oldIDs:=old.toFinset.image ids
  let futureIDs:=U.image ids
  have split : Disjoint futureIDs oldIDs:=by
    rw [disjoint_left];rintro i yes earlier
    obtain ⟨y,hy,ey⟩:=mem_image.mp yes
    obtain ⟨x,hx,ex⟩:=mem_image.mp earlier
    exact apart x (List.mem_toFinset.mp hx) y hy (id.injective (ex.trans ey.symm))
  let f (z x : Fin m→Bool):= ((future (seen x) (incoming z)).toOuterMeasure E).toReal
  have sep1 (x y z : Fin m→Bool) (same : ∀i∈futureIDs,x i=y i) : f x z=f y z := by
    have eq : incoming x=incoming y:=by
      ext v;simp only [incoming,markedSubset,mem_filter]
      exact and_congr_right (fun present=>by rw [same _ (mem_image_of_mem ids present)])
    simp only [f,eq]
  have sep2 (x y z : Fin m→Bool) (same : ∀i∈oldIDs,y i=z i) : f x y=f x z := by
    have eq : seen y=seen z:=by
      unfold seen;congr 1
      apply List.filter_congr;intro v hv
      exact same _ (mem_image_of_mem ids (List.mem_toFinset.mpr hv))
    simp only [f,eq]
  rw [←two_disjoint_reads μ false futureIDs oldIDs split f sep1 sep2]
  congr 1;funext z
  rw [←label_replay q old id simple,PMF.bind_map,finite_bind_event,field_mean]
  rfl

end MatchingPTAS.CausalCall
