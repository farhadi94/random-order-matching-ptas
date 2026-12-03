import MatchingPTAS.ResourceGuardGrid
import MatchingPTAS.ResourceProvenance

/-! # Preservation of the fixed-denominator invariant by the real controller -/
namespace MatchingPTAS.Resources
open SamplingDriver
variable {n k cap b D A U S : ℕ}

def Structural (s : Frame n k cap b) := ∀j : Fin k,scratchAlive s.scratch[j.val]=true ∧ isStopped s.boxes[j.val]=false

def Permitted (code : CopyCode n k cap b) (D A S : ℕ) : Window k→Prop
  | .candidates g i=>∀j,code.group j=g → ∀(s : Frame n k cap b) rows,rows.length≤cap → ∀v,
      OnGrid D A (code.score s.colors s.censors s.boxes j i rows v)
  | .close _ i=>i+1≤S
  | .freeze _ m=>m≤S
  | _=>True

private theorem ginitial : GridSnap D U S (initial n) := ⟨GridArray.zero D U,by intro v;simp [initial]⟩
theorem grid_empty (χ : Vector (Finset (Fin n)) b) : GridFrame D A U S (emptyFrame (k:=k) (cap:=cap) χ) := by
  intro j;simp only [emptyFrame,Vector.getElem_replicate];exact ⟨ginitial,trivial⟩

private theorem gstart (old : WorkSlot n cap) (xs : List (Record n)) (h : GridSlot D A U S old) :
    GridSlot D A U S (replaySlot old xs) := by
  cases old with
  | frozen p=>
    by_cases fit : xs.length≤cap
    · simpa only [replaySlot,dif_pos fit,GridSlot] using h
    · simp only [replaySlot,dif_neg fit,GridSlot]
  | _=>trivial

private theorem gcand (old : WorkSlot n cap) (h : GridSlot D A U S old) (i : ℕ) (score : List (Record n)→Fin n→ℚ)
    (bound : ∀rows,rows.length≤cap → ∀v,OnGrid D A (score rows v)) :
    GridSlot D A U S (openCandidates i score old) := by
  cases old with
  | reference p bx=>cases bx with
    | stopped=>trivial
    | live rows small=>exact ⟨h,by intro v;simpa using bound rows small v,h.1⟩
  | _=>trivial

private theorem gdeg (old : WorkSlot n cap) (h : GridSlot D A U S old) :
    GridSlot D A U S (openDegrees old) := by
  cases old with
  | candidates p T w q=>exact ⟨h.1,h.2.2,GridArray.zero D U⟩
  | _=>trivial

private theorem gclose (old : WorkSlot n cap) (h : GridSlot D A U S old) (i : ℕ) (lev : i+1≤S) (lim : ℚ) :
    GridSlot D A U S (completeStage i lim old) := by
  cases old with
  | degrees p T vals counts=>
    refine ⟨h.2.1,?_⟩
    intro v
    change (Vector.ofFn _ : Vector ℕ n)[v.val]≤S
    simp only [Vector.getElem_ofFn]
    split
    · exact lev
    · exact h.1.2 v
  | _=>trivial

private theorem gfrozen (old : WorkSlot n cap) (h : GridSlot D A U S old) (i : ℕ) (hi : i≤S) :
    GridPol S (frozenStatus old i) := by
  cases old with
  | frozen p=>exact ⟨hi,h.2⟩
  | _=>trivial

theorem grid_entry (code : CopyCode n k cap b) (w : Window k) (s : Frame n k cap b)
    (per : Permitted code D A S w) (old : GridFrame D A U S s) {f : Frame n k cap b}
    (has : f∈(enterWindow code w s).support) : GridFrame D A U S f := by
  cases w with
  | mark g=>obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp has;exact old
  | reference g i=>
    obtain ⟨hits,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp has
    intro j;refine ⟨?_,(old j).2⟩;simp only [groupMap_at];split
    · exact gstart _ hits (old j).1
    · exact (old j).1
  | candidates g i=>
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp has
    intro j;refine ⟨?_,(old j).2⟩;simp only [groupMap_at];split
    · exact gcand _ (old j).1 _ _ (per j ‹_› s)
    · exact (old j).1
  | degrees g i=>
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp has
    intro j;refine ⟨?_,(old j).2⟩;simp only [groupMap_at];split
    · exact gdeg _ (old j).1
    · exact (old j).1
  | close g i=>
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp has
    intro j;refine ⟨?_,(old j).2⟩;simp only [groupMap_at];split
    · exact gclose _ (old j).1 i per _
    · exact (old j).1
  | freeze g m=>
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp has
    intro j;simp only [groupMap_at];by_cases hj : code.group j=g
    · simp only [if_pos hj];exact ⟨ginitial,gfrozen _ (old j).1 m per⟩
    · simpa only [if_neg hj] using old j

theorem grid_physical (code : CopyCode n k cap b) (w : Option (Window k)) (s : Frame n k cap b)
    (votes : Vector Bool k) (r : Record n) (old : GridFrame D A U S s) (d : 0<D) (da : D≤A) :
    GridFrame D A (U+A) S (applyPhysical code w s votes r) := by
  have same (j : Fin k) := (old j).1.mono (Nat.le_add_right U A)
  have update (g : Fin k) (yes : Fin k→Bool) (j : Fin k) :
      GridSlot D A (U+A) S (groupMap code g s.scratch (fun z old=>onArrival old (yes z) r))[j.val] := by
    rw [groupMap_at];split
    · exact grid_arrival _ _ r (old j).1 d da
    · exact same j
  intro j
  cases w with
  | none=>exact ⟨same j,(old j).2⟩
  | some w=>cases w with
    | mark g=>dsimp only [applyPhysical];split <;> exact ⟨same j,(old j).2⟩
    | reference g i=>exact ⟨update g _ j,(old j).2⟩
    | candidates g i|degrees g i=>exact ⟨update g _ j,(old j).2⟩
    | close _ _|freeze _ _=>exact ⟨same j,(old j).2⟩

end MatchingPTAS.Resources
