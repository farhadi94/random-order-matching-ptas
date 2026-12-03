import MatchingPTAS.CausalFreezeMemory

/-! From the instant of its common freeze, a slot contains precisely the
original labels it accepts. At EOF its exact edge set therefore serves
both the rank guarantee and the archive cardinality guarantee. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset PrefixOrders UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

theorem final_slot_rows (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (j : Fin k)
    (frozen : ∀w∈ss.map Prod.fst,∀u : Fin k,u.val<j.val+1→freezer w≠some (c.group u))
    (s : Position n k cap b) (z : Master n k cap b m D)
    (out : z∈((physicalRequests c guard D id tab ss s).bind (finishMaster c guard D id tab)).support)
    (f last : Frame n k cap b) (beg : s.1.current=some f) (alive : z.2.current=some last)
    (live : isStopped last.boxes[j.val]=false) (empty : f.boxes[j.val].rows=[])
    (causal : readsEarlier (c.candidate f.colors)) :
    last.boxes[j.val].rows.toFinset=s.2.filter (fun x=>(promisedVotes c f D id tab x)[j.val]) := by
  obtain ⟨_,ops,all,freeze,visit⟩:=original_suffix c guard id D tab ss j frozen s z out
  have init : samePrefix (j.val+1) f f.boxes s.1:=by
    intro u eq;rw [beg] at eq;cases eq;exact ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
  have box:=((unchanged_prefix_slots c _ D (j.val+1) id tab f causal ops freeze f.boxes s.1 z.2 init visit last alive).2 j
    (Nat.lt_succ_self _)).2
  rw [box] at live ⊢
  ext x
  simp only [List.mem_toFinset,live_advanced_row f.boxes _ (offeredRows ops) j live,empty,List.not_mem_nil,false_or,mem_filter]
  rw [←order_set all,List.mem_toFinset]

theorem final_slot_weight_and_size (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (j g : Fin k)
    (frozen : ∀w∈ss.map Prod.fst,∀u : Fin k,u.val<j.val+1→freezer w≠some (c.group u))
    (s : Position n k cap b) (z : Master n k cap b m D)
    (out : z∈((physicalRequests c guard D id tab ss s).bind (finishMaster c guard D id tab)).support)
    (f last prior : Frame n k cap b) (beg : s.1.current=some f) (alive : z.2.current=some last)
    (live : isStopped last.boxes[j.val]=false) (empty : f.boxes[j.val].rows=[])
    (causal : readsEarlier (c.candidate f.colors)) (recipe : TestRecipe k b) (w : Edge n→ℕ)
    (before : Finset (Record n)) (r limit : ℕ) (γ : ℚ)
    (good : (atFreeze c id tab g j recipe w prior f before s.2).passes r limit γ) :
    let cert:=atFreeze c id tab g j recipe w prior f before s.2
    let A:=edgeSet last.boxes[j.val].rows.toFinset
    A=cert.selected ∧ A.card≤limit ∧ (Acquisition.benchmark cert.candidates cert.eligible:ℚ)/33-3*γ*r <
      optimumWeight (LoadTransfer.internalEdges A cert.eligible) (fun _=>1) := by
  intro cert A
  have eq : A=cert.selected:=congrArg edgeSet (final_slot_rows c guard id tab ss j frozen s z out f last beg alive live empty causal)
  exact ⟨eq,eq.symm ▸ good⟩

end MatchingPTAS.CausalCall
