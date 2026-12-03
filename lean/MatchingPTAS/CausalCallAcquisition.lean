import MatchingPTAS.CausalCallProgress
import MatchingPTAS.SamplingAcquisition

/-! The acquisition inequality applies to the same physical cap and the
same original record labels as the growing matching subgraph. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength PriceRound Sampling Acquisition LoadTransfer
open scoped Classical
variable {n cap k : ℕ}

private theorem fold_stopped {α : Type*} (xs : List α) :
    xs.foldl Box.offer (.stopped : Box α cap)=.stopped := by induction xs <;> simp_all [Box.offer]

private theorem fold_full {α : Type*} (xs s : List α) (h : s.length≤cap) (tooMany : cap<s.length+xs.length) :
    xs.foldl Box.offer (.live s h : Box α cap)=.stopped := by
  induction xs generalizing s with
  | nil => simp at tooMany;omega
  | cons x xs ih =>
    by_cases room : s.length<cap
    · simp only [List.foldl_cons,Box.offer,room,dif_pos]
      exact ih _ _ (by simp at tooMany ⊢;omega)
    · simp [Box.offer,room,fold_stopped]

/-- The acquisition module uses a strict cutoff, so its parameter is
one greater than the number of stored records allowed in a box. -/
theorem physical_slot_return (xs : List (Record n)) (keep : Edge n → Bool)
    (uniq : (xs.map Record.edge).Nodup) :
    edgeSet (((xs.filter (fun x => keep x.edge)).foldl Box.offer
      (.live [] (by simp) : Box (Record n) cap)).rows.toFinset)=
      archiveFromStream (cap+1) keep (xs.map Record.edge) := by
  classical
  let seen := xs.filter (fun x => keep x.edge)
  have mapEq : seen.map Record.edge=(xs.map Record.edge).filter keep := by
    simp [seen,List.filter_map,Function.comp_def]
  have nodup : (seen.map Record.edge).Nodup := mapEq ▸ uniq.filter _
  have fset : edgeSet seen.toFinset=(xs.map Record.edge).toFinset.filter (fun e=>keep e) := by
    ext e
    simp only [edgeSet,mem_image,List.mem_toFinset,seen,List.mem_filter,mem_filter,List.mem_map]
    constructor
    · rintro ⟨x,⟨hx,hk⟩,rfl⟩;exact ⟨⟨x,hx,rfl⟩,hk⟩
    · rintro ⟨⟨x,hx,rfl⟩,hk⟩;exact ⟨x,⟨hx,hk⟩,rfl⟩
  have number : (edgeSet seen.toFinset).card=seen.length := by
    change (seen.toFinset.image Record.edge).card=_
    have edges : seen.toFinset.image Record.edge=(seen.map Record.edge).toFinset := by ext; simp
    rw [edges,List.toFinset_card_of_nodup nodup,List.length_map]
  rw [archive_exact,←fset,number]
  by_cases ok : seen.length≤cap
  · rw [if_pos (by omega),Box.fullBuffer cap seen [] (by simpa using ok)]
    simp [Box.rows]
  · rw [if_neg (by omega),fold_full seen [] (by simp) (by simpa using lt_of_not_ge ok)]
    simp [Box.rows,edgeSet]

def boolSet (F : Fin n → Bool) : Finset (Fin n) := univ.filter fun v => F v

theorem internal_keep (J : Finset (Edge n)) (F : Fin n → Bool) :
    internalEdges J (boolSet F)=keepVertices J F := by
  ext; simp [internalEdges,boolSet,keepVertices]

/-- The strict success event in physical_acquisition implies the exact
per-test inequality in capture_from_slots at β=1/33. This proposition
also carries the original-record content of the returned slot through
the whole comparison. -/
theorem actual_test_hit (a : RoundData n) (τ r : ℝ) (p : Test a.W τ) (z : Fin n → ℝ)
    (d : Acquisition.Input n) (xs : List (Record n)) (keep : Edge n → Bool)
    (inputs : d.suffix=xs.map Record.edge) (uniq : d.suffix.Nodup) (loss : ℚ)
    (budget : (loss:ℝ)≤((1/33:ℝ)*a.mu τ/4)*r)
    (hit :
      (benchmark (a.J.filter (fun e => publicTest a τ p e)) (boolSet (vertexTest a τ p z)):ℚ)/33-loss <
      optimumWeight (internalEdges (returned (cap+1) d keep) (boolSet (vertexTest a τ p z))) (fun _=>1)) :
    (1/33:ℝ)*(optimumWeight (keepVertices (a.J.filter (fun e => publicTest a τ p e)) (vertexTest a τ p z)) (fun _=>1):ℝ) ≤
      (optimumWeight (keepVertices (edgeSet (((xs.filter (fun x=>keep x.edge)).foldl Box.offer
        (.live [] (by simp) : Box (Record n) cap)).rows.toFinset)) (vertexTest a τ p z)) (fun _=>1):ℝ)+
      ((1/33:ℝ)*a.mu τ/4)*r := by
  have hw (B : Finset (Edge n)) (F : Fin n → Bool) :
      (benchmark B (boolSet F):ℚ)=optimumWeight (keepVertices B F) (fun _=>1) := by
    simp [benchmark,optimumWeight,internal_keep,unitWeight]
  rw [hw,internal_keep] at hit
  rw [physical_slot_return _ _ (inputs ▸ uniq),←inputs]
  have hi := (Rat.cast_lt (K:=ℝ)).2 hit
  push_cast at hi
  change _ ≤ (optimumWeight (keepVertices (returned (cap+1) d keep) (vertexTest a τ p z)) (fun _=>1):ℝ)+_
  linarith

end MatchingPTAS.CausalCall
