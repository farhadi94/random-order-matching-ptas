import MatchingPTAS.ResourceFairStageGrid
import MatchingPTAS.ResourceFairTrace
import MatchingPTAS.ResourceFairPrefixBits

/-! Grid bounds for the live state after any prefix, including a prefix
shorter than the initially sampled training quotas. -/
noncomputable section
namespace MatchingPTAS.Resources
variable {J X : Type} {D A S n k cap b c : ℕ}

private theorem norm_scope (p : List (J×ℕ)) (ok : J→Prop) (h : ∀z∈p,ok z.1) :
    (∀j∈(advance p).1,ok j) ∧ (∀z∈(advance p).2.tail,ok z.1) := by
  induction p with
  | nil=>simp [advance]
  | cons z qs ih=>
    obtain ⟨j,q⟩:=z
    have tail:=fun z hz=>h z (List.mem_cons_of_mem (j,q) hz)
    obtain ⟨a,b⟩:=ih tail
    have here:=h (j,q) List.mem_cons_self
    cases q with
    | zero=>simpa [advance] using And.intro (And.intro here a) b
    | succ q=>simpa [advance] using And.intro here tail

private theorem next_scope (p : ClockPC J) (ok : J→Prop) (h : ∀z∈p.tail,ok z.1) :
    (∀j∈(afterOne p).1,ok j) ∧ (∀z∈(afterOne p).2.tail,ok z.1) := by
  obtain ⟨s,rest⟩:=p
  cases s with
  | none=>simpa [afterOne] using h
  | some z=>
    obtain ⟨j,r⟩:=z
    cases r with
    | zero=>exact norm_scope _ _ h
    | succ r=>simpa [afterOne] using h

theorem prefix_scope (plan : List (J×ℕ)) (xs : List X) (ok : J→Prop) (h : ∀z∈plan,ok z.1) :
    ∀a∈prefixOps plan xs,match a with | .boundary j=>ok j | .arrival ..=>True := by
  have entries (ls : List J) (legal : ∀j∈ls,ok j) :
      ∀a∈entryOps (X:=X) ls,match a with | .boundary j=>ok j | .arrival ..=>True := by
    intro a ha;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ha;exact legal j hj
  have run (pc : ClockPC J) (init : ∀z∈pc.tail,ok z.1) :
      ∀a∈oneTrace pc xs,match a with | .boundary j=>ok j | .arrival ..=>True := by
    induction xs generalizing pc with
    | nil=>simp [oneTrace]
    | cons x xs ih=>
      obtain ⟨leg,tail⟩:=next_scope pc ok init
      intro a ha;simp only [oneTrace,List.mem_cons,List.mem_append] at ha
      rcases ha with (rfl|train)|later
      · trivial
      · exact entries _ leg _ train
      · exact ih _ tail _ later
  obtain ⟨init,rest⟩:=norm_scope plan ok h
  intro a ha;rcases List.mem_append.mp ha with first|later
  · exact entries _ init _ first
  · exact run _ rest _ later

theorem prefix_arrival_count (plan : List (Window k×ℕ)) (xs : List (Record n)) :
    ((prefixOps plan xs).map clockCost).sum=xs.length := by
  have zero (js : List (Window k)) : ((entryOps (X:=Record n) js).map clockCost).sum=0 := by
    induction js with
    | nil=>rfl
    | cons j js ih=>simpa [entryOps,List.map_map,Function.comp_def,clockCost] using ih
  have run (pc : ClockPC (Window k)) : ((oneTrace pc xs).map clockCost).sum=xs.length := by
    induction xs generalizing pc with
    | nil=>rfl
    | cons x xs ih=>simp [oneTrace,clockCost,zero,ih,Nat.add_comm]
  simp [prefixOps,zero,run]

theorem fair_reached_grid (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N retry : ℕ)
    (xs : List (Record n)) (legal : ∀z∈ss,Permitted code D A S z.1) (pd : 0<D) (da : D≤A) :
    let M:=fairCopy code guard colors ss N retry
    ∀s∈(M.read M.start xs).support,optionGrid D A (xs.length*A) S s.2 := by
  intro M s hs
  let pr:=fairProgram code guard colors retry
  let q:=fairQuotas N retry ss
  let law : PMF (ClockPC (Window k)×Option (Frame n k cap b)):=M.read M.start xs
  have eq:=prefix_clock_frame pr q xs
  change law.map Prod.snd=q.bind (fun p=>evalOps pr pr.start (prefixOps p xs)) at eq
  have live : s.2∈(law.map Prod.snd).support:=(PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩
  rw [eq] at live
  obtain ⟨p,hp,run⟩:=(PMF.mem_support_bind_iff _ _ _).mp live
  have ideal:=(CoinPlan.fair_support retry (planTree N ss N le_rfl)) hp
  rw [planTree_law] at ideal
  have layout:=(drawnPlan_spec ss N p ideal).1
  have phases (z) (hz:z∈p) : Permitted code D A S z.1 := by
    have member:=List.mem_map_of_mem (f:=Prod.fst) hz
    rw [layout] at member
    obtain ⟨j,hj,eq⟩:=List.mem_map.mp member
    exact eq ▸ legal _ hj
  have start : ∀z∈pr.start.support,optionGrid D A 0 S z := by
    intro z hz;obtain ⟨χ,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
    change optionGrid _ _ _ _ (if guard (emptyFrame χ) then _ else _)
    split
    · exact grid_empty _
    · trivial
  have permitted : ∀o∈prefixOps p xs,safeOp code D A S o:=by
    intro o ho;have yes:=prefix_scope p xs (Permitted code D A S) phases o ho;cases o <;> exact yes
  have inspect:=fair_grid_path code guard colors retry (prefixOps p xs) pr.start start
    permitted pd da s.2 run
  simpa only [prefix_arrival_count,Nat.zero_add] using inspect

end MatchingPTAS.Resources
