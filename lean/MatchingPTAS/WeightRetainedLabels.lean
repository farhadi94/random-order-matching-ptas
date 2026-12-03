import MatchingPTAS.WeightManuscriptDecoder

/-! Carry an input edge's original weight alongside its retained identifier.
A transition can keep earlier rows and add the current row. Labels of
retired edges are released immediately. -/
namespace MatchingPTAS.WeightBlocks
open Finset
variable {n : ℕ}

def rowKeys (rows : List (Record n)) := (rows.map Record.edge).toFinset

/-- Replace the old label of the arriving edge before pruning the table. -/
def carryOriginal (keep : Finset (Edge n)) (old : List (Record n)) (r : Record n) :=
  (r :: old.filter (fun x=>decide (x.edge≠r.edge))).filter (fun x=>decide (x.edge∈keep))

theorem carry_original_keys (keep : Finset (Edge n)) (old : List (Record n)) (r : Record n) :
    rowKeys (carryOriginal keep old r) = keep ∩ insert r.edge (rowKeys old) := by
  ext e
  simp only [rowKeys,carryOriginal,List.mem_toFinset,List.mem_map,List.mem_filter,
    decide_eq_true_eq,List.mem_cons,Finset.mem_inter,Finset.mem_insert]
  constructor
  · rintro ⟨x,⟨hx,kept⟩,rfl⟩
    refine ⟨kept,?_⟩
    rcases hx with rfl | ⟨oldRow,_⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x,oldRow,rfl⟩
  · rintro ⟨kept,hit⟩
    by_cases new : e=r.edge
    · exact ⟨r,⟨Or.inl rfl,new ▸ kept⟩,new.symm⟩
    · obtain ⟨x,hx,id⟩:=hit.resolve_left new
      exact ⟨x,⟨Or.inr ⟨hx,id ▸ new⟩,id ▸ kept⟩,id⟩

theorem carry_original_sound (P : Record n → Prop) (keep : Finset (Edge n)) (old : List (Record n))
    (r : Record n) (seen : ∀q∈old,P q) (given : P r) :
    ∀q∈carryOriginal keep old r,P q := by
  intro q hq
  rcases List.mem_cons.mp (List.mem_filter.mp hq).1 with rfl | prev
  · exact given
  · exact seen q (List.mem_filter.mp prev).1

theorem carry_original_rows (keep : Finset (Edge n)) (old : List (Record n)) (r : Record n)
    (unique : (old.map Record.edge).Nodup) :
    ((carryOriginal keep old r).map Record.edge).Nodup ∧ (carryOriginal keep old r).length≤keep.card := by
  have sub : ((old.filter (fun x=>decide (x.edge≠r.edge))).map Record.edge).Sublist (old.map Record.edge):=
    List.filter_sublist.map _
  have before : ((r::old.filter (fun x=>decide (x.edge≠r.edge))).map Record.edge).Nodup:=by
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,unique.sublist sub⟩
    intro mem
    obtain ⟨x,hx,eq⟩:=List.mem_map.mp mem
    exact (of_decide_eq_true (List.mem_filter.mp hx).2) eq
  have unique' : ((carryOriginal keep old r).map Record.edge).Nodup:=
    before.sublist (List.filter_sublist.map _)
  refine ⟨unique',?_⟩
  have bound := Finset.card_le_card ((show keep ∩ insert r.edge (rowKeys old) ⊆ keep from Finset.inter_subset_left))
  rw [←carry_original_keys keep old r,rowKeys,List.toFinset_card_of_nodup unique',List.length_map] at bound
  exact bound

end MatchingPTAS.WeightBlocks
