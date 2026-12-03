import MatchingPTAS.CausalCallWindow

/-! Concrete one-pass boundary order and a reachable-state invariant for
the global policy bank. Only an actual scheduled freeze can activate a
previously empty slot. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources
open scoped Classical
variable {n k cap b O I D : ℕ}

def trainingWindows (g : Fin k) (N : ℕ) : List (Window k) :=
  (List.range N).flatMap (fun i=>[.reference g i,.candidates g i,.degrees g i,.close g i])

def isTraining (I D : ℕ) (g : Fin k) : Bool :=
  decide (g.val%D=0 ∧ (g.val/D)%(I+1)≠0)

def groupWindows (I D : ℕ) (N : Fin k→ℕ) (g : Fin k) : List (Window k) :=
  if g.val%D≠0 then [] else if (g.val/D)%(I+1)=0 then [.mark g]
  else [.mark g]++trainingWindows g (N g)++[.freeze g (N g)]

def windows (I D : ℕ) (N : Fin k→ℕ) := (List.finRange k).flatMap (groupWindows I D N)

def freezer (w : Window k) : Option (Fin k) := match w with | .freeze g _=>some g | _=>none

theorem freeze_schedule (I D : ℕ) (N : Fin k→ℕ) :
    (windows I D N).filterMap freezer=(List.finRange k).filter (isTraining I D) := by
  have no (g : Fin k) (L : ℕ) : (trainingWindows g L).filterMap freezer=[] := by
    unfold trainingWindows
    rw [List.filterMap_flatMap]
    simp [freezer]
  have each (g : Fin k) : (groupWindows I D N g).filterMap freezer=if isTraining I D g then [g] else [] := by
    by_cases h : g.val%D=0 <;> by_cases t : (g.val/D)%(I+1)=0 <;>
      simp [groupWindows,isTraining,h,t,freezer]
    change (trainingWindows g (N g)++[Window.freeze g (N g)]).filterMap freezer=[g]
    rw [List.filterMap_append,no];rfl
  have all (xs : List (Fin k)) : (xs.flatMap (groupWindows I D N)).filterMap freezer=xs.filter (isTraining I D) := by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>
      rw [List.flatMap_cons,List.filterMap_append,each,ih]
      cases h : isTraining I D x <;> simp [h]
  exact all _

theorem chronological_freezes (I D : ℕ) (N : Fin k→ℕ) :
    ((windows I D N).filterMap freezer).Pairwise (·<·) := by
  rw [freeze_schedule]
  exact (List.pairwise_lt_finRange k).filter _

/-- All completed freeze IDs before a future scheduled group are strictly
smaller. No future interval quotas enter this history. -/
theorem chronological_prefix (I D : ℕ) (N : Fin k→ℕ) (past middle tail : List (Window k))
    (g : Fin k) (stages : ℕ)
    (timeline : windows I D N=past++(middle++(.freeze g stages)::tail)) :
    ∀i∈past.filterMap freezer,i<g := by
  have h:=chronological_freezes I D N
  rw [timeline,List.filterMap_append] at h
  intro i hi
  exact (List.pairwise_append.mp h).2.2 i hi g (by simp [freezer])

theorem scheduled_outer (pos : 0<D) (o : Fin O) (N : Fin (O*(I+1)*D)→ℕ) :
    groupWindows I D N (groupID pos o (0:Fin (I+1)))=[.mark (groupID pos o (0:Fin (I+1)))] := by
  simp [groupWindows,groupID,slotID,epoch,Nat.mul_div_left _ pos]

theorem scheduled_inner (pos : 0<D) (o : Fin O) (i : Fin I) (N : Fin (O*(I+1)*D)→ℕ) :
    let g:=groupID pos o i.succ
    groupWindows I D N g=[.mark g]++trainingWindows g (N g)++[.freeze g (N g)] := by
  intro g
  have bin : g.val=epoch o i.succ*D := by simp [g,groupID,slotID]
  have resid : epoch o i.succ%(I+1)=i.val+1 := by
    rw [epoch,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.succ.isLt];rfl
  simp [groupWindows,bin,Nat.mul_div_left _ pos,resid]

inductive Reach (cfg : CopyCode n k cap b) (start : Frame n k cap b) : List (Window k) → Frame n k cap b → Prop
  | init : Reach cfg start [] start
  | arrival {q s} (prior : Reach cfg start q s) (w : Option (Window k)) (z : Vector Bool k) (x : Record n) :
      Reach cfg start q (applyPhysical cfg w s z x)
  | boundary {q s s'} (prior : Reach cfg start q s) (w : Window k)
      (legal : s' ∈ (enterWindow cfg w s).support) : Reach cfg start (q++[w]) s'

theorem other_policies (cfg : CopyCode n k cap b) (w : Window k) (s s' : Frame n k cap b)
    (possible : s'∈(enterWindow cfg w s).support) (j : Fin k) (off : freezer w≠some (cfg.group j)) :
    s'.policies[j.val]=s.policies[j.val] := by
  cases w with
  | mark g =>
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp possible
    rfl
  | reference g i =>
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp possible
    rfl
  | candidates g i | degrees g i | close g i =>
    simp only [enterWindow,PMF.support_pure,Set.mem_singleton_iff] at possible
    subst s';rfl
  | freeze g i =>
    simp only [enterWindow,PMF.support_pure,Set.mem_singleton_iff] at possible
    subst s'
    have ne : cfg.group j≠g := fun h=>off (congrArg some h.symm)
    simp [groupMap,ne]

theorem reachable_before_freeze (cfg : CopyCode n k cap b) (colors : Vector (Finset (Fin n)) b)
    {ws : List (Window k)} {s : Frame n k cap b}
    (run : Reach cfg (emptyFrame colors) ws s) (j : Fin k) (notYet : cfg.group j∉ws.filterMap freezer) :
    s.policies[j.val]=none := by
  induction run with
  | init=>simp [emptyFrame]
  | arrival prior w z x ih=>rw [(freeze_fields _ _ _ _ _).2];exact ih notYet
  | boundary prior w possible ih=>
    rw [List.filterMap_append] at notYet
    have old : cfg.group j∉List.filterMap freezer _ := fun h=>notYet (List.mem_append_left _ h)
    have ne : freezer w≠some (cfg.group j) := fun eq=>notYet (by simp [eq])
    rw [other_policies _ w _ _ possible j ne]
    exact ih old

/-- At any reachable prefix preceding the current aligned training group,
future policy slots are empty. This is an invariant of the concrete code. -/
theorem future_untrained (D : ℕ) (pos : 0<D) (base : CopyCode n k cap b)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool)
    (colors : Vector (Finset (Fin n)) b) (boundary : ℕ)
    {ws : List (Window k)} {s : Frame n k cap b}
    (run : Reach (configured D base pub) (emptyFrame colors) ws s)
    (chron : ∀g∈ws.filterMap freezer,g.val<boundary*D)
    (i : Fin k) (later : LE.le (boundary * D) i.val) : s.policies[i.val]=none := by
  apply reachable_before_freeze _ _ run i
  intro h
  have low:=chron _ h
  change i.val/D*D<boundary*D at low
  have ord : i.val/D<boundary := by
    by_contra! hn
    exact (not_lt_of_ge (Nat.mul_le_mul_right D hn)) low
  exact (not_lt_of_ge later) ((Nat.div_lt_iff_lt_mul pos).mp ord)

theorem untrained_tickets_irrelevant (permit : Fin k→Vector Bool k→Record n→Bool)
    (policies : Vector (Option (Departure n)) k) (c : ℕ)
    (empty : ∀j : Fin k,c≤j.val→policies[j.val]=none)
    (t u : Fin k→Bool) (same : ∀j : Fin k,j.val<c→t j=u j) (x : Record n) :
    voteBits permit policies x t=voteBits permit policies x u := by
  have aux (js : List (Fin k)) (s : Vector Bool k) :
      js.foldl (fun s j=>ticketStep permit policies x j s (t j)) s=
      js.foldl (fun s j=>ticketStep permit policies x j s (u j)) s := by
    induction js generalizing s with
    | nil=>rfl
    | cons j js ih=>
      simp only [List.foldl_cons]
      have h : ticketStep permit policies x j s (t j)=ticketStep permit policies x j s (u j) := by
        by_cases hj : j.val<c
        · rw [same _ hj]
        · simp [ticketStep,empty _ (Nat.le_of_not_gt hj)]
      rw [h,ih]
  exact aux _ _

end MatchingPTAS.CausalCall
