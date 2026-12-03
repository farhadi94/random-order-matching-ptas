import MatchingPTAS.CausalThreeWindowDates
import MatchingPTAS.SamplingTrainingBlocks
import MatchingPTAS.SamplingPhysicalOrder

/-! Projecting all three physical original-record dates to one test.
Earlier reference records replay on the same label, while candidates
are sampled without replacement from the still unread original labels. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PrefixOrders UnknownLength Resources SamplingDriver Concentration
open scoped Classical
variable {n m : ℕ}

private theorem filtered_edges (xs : List (Record n)) (q : Record n→Bool) :
    ((xs.filter q).map Record.edge).toFinset=edgeSet (xs.toFinset.filter (fun x=>q x)) := by
  ext e;simp [edgeSet]

private theorem filter_dates (U : Finset (Record n)) (q : Record n→Bool) (z : Edge n→Prop) [DecidablePred z] :
    edgeSet ((U.filter fun x=>z x.edge).filter fun x=>q x)=(edgeSet (U.filter fun x=>q x)).filter z := by
  ext e
  simp only [edgeSet,mem_image,mem_filter]
  constructor
  · rintro ⟨x,⟨⟨u,when⟩,yes⟩,rfl⟩;exact ⟨⟨x,⟨u,yes⟩,rfl⟩,when⟩
  · rintro ⟨⟨x,⟨u,yes⟩,rfl⟩,when⟩;exact ⟨x,⟨⟨u,when⟩,yes⟩,rfl⟩

private theorem ordered_candidate (G : GraphInput n) (U : Finset (Record n)) (orig : U⊆G.records)
    (sel : Record n→Bool) (xs : List (Edge n)) (simple : xs.Nodup) (belongs : xs.toFinset=edgeSet (U.filter fun x=>sel x))
    (z : Edge n→Prop) [DecidablePred z] (rows : List (Record n)) (ordered : rows∈orders (U.filter (fun x=>z x.edge))) :
    ((rows.filter sel).map Record.edge).Perm (xs.filter (fun e=>decide (z e))) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · apply List.Nodup.map_on _ ((order_nodup ordered).filter _)
    intro x hx y hy eq
    have member (u) (hu : u∈rows.filter sel) : u∈G.records := by
      have hs : u∈rows.toFinset:=List.mem_toFinset.mpr (List.mem_filter.mp hu).1
      rw [order_set ordered] at hs
      exact orig (mem_filter.mp hs).1
    exact record_injective G (member _ hx) (member _ hy) eq
  · exact simple.filter _
  · rw [filtered_edges,order_set ordered,filter_dates]
    ext e;simp [←belongs]

theorem project_stage_dates (G : GraphInput n) (id : Edge n↪Fin m) (old : List (Record n)) (U : Finset (Record n))
    (orig : U⊆G.records) (ref cand : Record n→Bool) (H : Finset (Edge n)) (xs : List (Edge n))
    (reference : H=edgeSet (old.toFinset ∪ U.filter (fun x=>ref x)))
    (simple : xs.Nodup) (remaining : xs.toFinset=edgeSet (U.filter (fun x=>cand x)))
    (z d : Fin m→Option Bool) :
    let dates:=stageDates (fun (x : Record n)=>id x.edge) old U z d
    ∀(a b c : List (Record n)), a∈orders dates.first → b∈orders dates.second → c∈orders dates.third →
    let B : Batch n:=⟨(((a.filter ref).reverse++dates.replay).map Record.edge).toFinset,
      (b.filter cand).map Record.edge,(c.filter cand).map Record.edge⟩
    B.SameSample (clockBatch H xs id z d) ∧
      (afterThird xs id z d).toFinset=edgeSet (dates.rest.filter (fun x=>cand x)) := by
  intro dates a b c qa qb qc B
  let base : Finset (Record n):=U.filter (fun x=>z (id x.edge)=none)
  have before : ((U \ dates.first) \ dates.second)=base := by
    ext x;simp only [base,dates,stageDates,mem_sdiff,mem_filter]
    cases h : z (id x.edge) <;> simp [h] <;> rename_i value <;> cases value <;> simp
  have source : (beforeThird xs id z).toFinset=edgeSet (base.filter (fun x=>cand x)) := by
    rw [show edgeSet (base.filter (fun x=>cand x))=(edgeSet (U.filter (fun x=>cand x))).filter (fun e=>z (id e)=none) from filter_dates U cand (fun e=>z (id e)=none)]
    ext e;simp [beforeThird,←remaining]
  have degrees : dates.third=base.filter (fun x=>d (id x.edge)=some false) := congrArg (·.filter (fun x=>d (id x.edge)=some false)) before
  have tail : dates.rest=base.filter (fun x=>d (id x.edge)≠some false) := by
    change ((U \ dates.first) \ dates.second) \ dates.third=_
    rw [before,degrees]
    ext x;simp only [mem_sdiff,mem_filter];tauto
  constructor
  · constructor
    · change (((a.filter ref).reverse++dates.replay).map Record.edge).toFinset=H.filter (fun e=>z (id e)=some true)
      have union : ∀P Q : Finset (Record n),edgeSet (P∪Q)=edgeSet P∪edgeSet Q:=fun _ _=>Finset.image_union ..
      have replay : (dates.replay.map Record.edge).toFinset=(edgeSet old.toFinset).filter (fun e=>z (id e)=some true) := by
        change (((old.filter _).reverse).map Record.edge).toFinset=_
        simp only [List.map_reverse,List.toFinset_reverse,filtered_edges]
        ext e;simp [edgeSet];aesop
      simp only [List.map_append,List.toFinset_append,List.map_reverse,List.toFinset_reverse,filtered_edges,order_set qa,replay,
        reference,union,Finset.filter_union]
      rw [show edgeSet (dates.first.filter (fun x=>ref x))=(edgeSet (U.filter (fun x=>ref x))).filter (fun e=>z (id e)=some true) from filter_dates U ref (fun e=>z (id e)=some true),union_comm]
    · exact ordered_candidate G U orig cand xs simple remaining (fun e=>z (id e)=some false) b qb
    · rw [degrees] at qc
      exact ordered_candidate G base ((filter_subset ..).trans orig) cand (beforeThird xs id z)
        (simple.filter _) source (fun e=>d (id e)=some false) c qc
  · rw [tail,filter_dates base cand (fun e=>d (id e)≠some false)]
    ext e;simp [afterThird,←source]

end MatchingPTAS.CausalCall
