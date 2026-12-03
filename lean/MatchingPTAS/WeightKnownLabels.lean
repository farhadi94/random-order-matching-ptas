import MatchingPTAS.WeightBlockResources
import MatchingPTAS.ResourceProvenance

/-! The actual quota controller supplies weighted records to the outer
reductions, using only the rows retained in its frame at end of stream. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Finset PrefixOrders UnknownLength
variable {n k cap b : ℕ}

def frameLabels (c : CopyCode n k cap b) : Option (Frame n k cap b) → Finset (Record n)
  | none => ∅
  | some f =>
    let bank : Bank n k cap := fun j => f.boxes[j.val]
    selectedRecords bank (finishBank bank c.units c.radius c.weightBound)

def labeledKnown (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (quotas : PMF (List (Window k×ℕ))) : Labeled n where
  core := knownCopy c colors guard quotas
  finish := fun s => PMF.pure (frameLabels c s.2)
  projects := by
    intro s
    change (PMF.pure (frameLabels c s.2)).map edgeSet=PMF.pure (s.2.elim ∅ (unpackFrame c))
    cases h : s.2 with
    | none => simp [frameLabels,PMF.pure_map,edgeSet]
    | some f =>
      change (PMF.pure (frameLabels c (some f))).map edgeSet=PMF.pure (unpackFrame c f)
      rw [unpackFrame_eq]
      exact (labeledArchive (fun _ _ _ => false) c.units c.radius c.weightBound).projects (fun j => f.boxes[j.val])
  retained := by
    intro G xs order S obs
    obtain ⟨st,live,ended⟩ := (PMF.mem_support_bind_iff _ _ _).mp obs
    have result : S=frameLabels c st.2 := (PMF.mem_support_pure_iff _ _).mp ended
    rw [result]
    cases h : st.2 with
    | none => exact empty_subset _
    | some f =>
      have rows := known_frame_provenance guard c colors quotas xs st live f h
      intro x hx
      have stored := List.mem_toFinset.mp (mem_filter.mp hx).1
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp stored
      rw [←(order_set (S:=G.records) order)]
      exact List.mem_toFinset.mpr ((rows j).1 x hj)

theorem labeledKnown_matching (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (quotas : PMF (List (Window k×ℕ))) :
    AlwaysMatching (labeledKnown c colors guard quotas) := by
  intro st S obs
  have result : S=frameLabels c st.2 := (PMF.mem_support_pure_iff _ _).mp obs
  rw [result];cases h : st.2 with
  | none => simp [frameLabels,edgeSet,IsMatching]
  | some f =>
    exact archive_always_matching (fun _ _ _ => false) c.units c.radius c.weightBound
      (fun j => f.boxes[j.val]) _ ((PMF.mem_support_pure_iff _ _).mpr rfl)

end MatchingPTAS.WeightBlocks
