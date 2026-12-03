import MatchingPTAS.CausalMasterHistory
import MatchingPTAS.CausalBeforeActivation

/-! All sources and dormant-slot invariants needed by a conditional price
call follow from support of the common chronological experiment. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical
variable {n k cap b m : ℕ}

theorem cut_ready (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (ss : List (Window k×Request)) (G : GraphInput n) (id : Edge n↪Fin m)
    (D cut : ℕ) (tab : Fin m→EdgeTicket k D)
    (cold : ∀w∈ss.map Prod.fst,∀u : Fin k,cut≤u.val→freezer w≠some (c.group u))
    (h : FullHistory n k cap b) (yes : h∈(tracedStart colors guard).support)
    (st : Position n k cap b) (after : st∈(physicalRequests c guard D id tab ss (h,G.records)).support) :
    consumed G st ∧ blank cut st.1 := by
  have init:=initial_ready colors guard G cut h yes
  refine ⟨requests_valid G c guard D id tab ss (h,G.records) init.2 st after,?_⟩
  rw [physicalRequests,prefix_ops_fixed] at after
  obtain ⟨calendar,hc,atEnd⟩:=(PMF.mem_support_bind_iff _ _ _).mp after
  obtain ⟨f,hf,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp atEnd
  subst st
  apply before_activation c guard D cut id tab calendar.1 (tape_off c cut id ss cold _ calendar hc) h f init.1
  simpa only [staticRun,PMF.pure_bind] using hf

end MatchingPTAS.CausalCall
