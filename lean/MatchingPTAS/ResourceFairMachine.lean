import MatchingPTAS.ResourceFairKernel
import MatchingPTAS.ResourceEntireTree
import MatchingPTAS.WeightKnownLabels

/-! Each boundary and each physical arrival requests only fresh fair words
for its own transition. The clock and label decoder are unchanged. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset WeightBlocks
variable {n k cap b c : ℕ}

def fairProgram (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (t : ℕ) :
    QuotaProgram n (Window k) (Option (Frame n k cap b)) where
  start := (colors.fairLaw t).map (fun rows=>let f:=emptyFrame (cap:=cap) rows;if guard f then some f else none)
  enter := fun w s=>(frameAction code guard (.boundary w) s).fairLaw t
  offer := fun w s r=>(frameAction code guard (.arrival w r) s).fairLaw t
  finish := fun s=>PMF.pure (s.elim ∅ (unpackFrame code))

def fairQuotas {J : Type} (N t : ℕ) (ss : List (J×Request)) :
    PMF (List (J×ℕ)) := (planTree N ss N le_rfl).fairLaw t

def fairCopy (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N t : ℕ) :=
  quotaMachine (fairProgram code guard colors t) (fairQuotas N t ss)

private theorem mapSub {α β : Type} {p q : PMF α} (h : p.support ⊆ q.support) (f : α→β) :
    (p.map f).support⊆(q.map f).support := by
  simp only [PMF.support_map];exact Set.image_mono h

private theorem bindSub {α β : Type} {p q : PMF α} (h : p.support⊆q.support) {f g : α→PMF β}
    (hg : ∀x,(f x).support⊆(g x).support) : (p.bind f).support⊆(q.bind g).support := by
  intro s hs;obtain ⟨x,hx,hy⟩:=(PMF.mem_support_bind_iff _ _ _).mp hs
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨x,h hx,hg _ hy⟩

private theorem entriesSub {J V : Type} {f g : J→V→PMF V}
    (h : ∀j x,(f j x).support⊆(g j x).support) (ws : List J) (p q : PMF V)
    (sub : p.support⊆q.support) : (atEntries f p ws).support⊆(atEntries g q ws).support := by
  induction ws generalizing p q with
  | nil=>exact sub
  | cons j ws ih=>exact ih _ _ (bindSub sub (h j))

/-- Every state reached on an arbitrary prefix, including one used by a
wrong horizon guess, is reachable by the corresponding ideal controller. -/
theorem fair_prefix_support (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N t : ℕ)
    (xs : List (Record n)) :
    let F:=fairCopy code guard colors ss N t
    let M:=knownCopy code colors.law guard (drawPlan N ss)
    (F.read F.start xs).support ⊆ (M.read M.start xs).support := by
  intro F M
  let pr:=fairProgram code guard colors t
  let pi:=copyProgram code colors.law guard
  have primitive (op : Op (Window k) (Record n)) (s : Option (Frame n k cap b)) :
      ((frameAction code guard op s).fairLaw t).support ⊆ (opKernel pi op s).support := by
    rw [←frameAction_law code guard colors.law];exact CoinPlan.fair_support ..
  have enter (j s) : (pr.enter j s).support⊆(pi.enter j s).support:=primitive (.boundary j) s
  have quotas : (fairQuotas N t ss).support⊆(drawPlan N ss).support:=by
    rw [←planTree_law N ss N le_rfl];exact CoinPlan.fair_support ..
  have init : F.start.support⊆M.start.support := by
    apply bindSub quotas;intro p
    apply mapSub;apply entriesSub enter
    exact mapSub (CoinPlan.fair_support t colors) _
  have step (s : F.State) (x : Record n) : (F.step s x).support⊆(M.step s x).support := by
    apply mapSub;apply entriesSub enter;exact primitive (.arrival _ x) _
  have run (p q : PMF F.State) (h : p.support⊆q.support) :
      (F.read p xs).support ⊆ (M.read q xs).support := by
    induction xs generalizing p q with
    | nil=>exact h
    | cons x xs ih=>exact ih _ _ (bindSub h (fun s=>step s x))
  exact run _ _ init

def fairLabeled (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N t : ℕ) :
    Labeled n where
  core := fairCopy code guard colors ss N t
  finish := fun s=>PMF.pure (frameLabels code s.2)
  projects := (labeledKnown code colors.law guard (drawPlan N ss)).projects
  retained := by
    intro G xs hx S hs
    apply (labeledKnown code colors.law guard (drawPlan N ss)).retained G xs hx S
    apply bindSub (fair_prefix_support code guard colors ss N t xs) (fun _=>Set.Subset.rfl) hs

theorem fairLabeled_matching (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N t : ℕ) :
    AlwaysMatching (fairLabeled code guard colors ss N t) :=
  labeledKnown_matching code colors.law guard (drawPlan N ss)

end MatchingPTAS.Resources
