import MatchingPTAS.ResourceQuotaMachine

/-! # Pathwise clock and state invariants for a physical one-pass execution -/
namespace MatchingPTAS.Resources

def Supported {A : Type*} (P : A→Prop) (p : PMF A) := ∀s∈p.support,P s

theorem atEntries_preserves {A J : Type} (P : A→Prop) (enter : J→A→PMF A)
    (trans : ∀j s,P s→Supported P (enter j s)) (xs : List J) (initial : PMF A) (valid : Supported P initial) :
    Supported P (atEntries enter initial xs) := by
  induction xs generalizing initial with
  | nil => exact valid
  | cons j xs ih =>
    apply ih;intro x h
    obtain ⟨s,hs,hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact trans _ _ (valid _ hs) _ hx

private theorem payload_one {n : ℕ} {J A : Type} (pr : QuotaProgram n J A) (law : PMF (List (J×ℕ)))
    (P : A→Prop) (Q : Record n→Prop)
    (enter : ∀j s,P s→Supported P (pr.enter j s))
    (offer : ∀j s e,P s→Q e→Supported P (pr.offer j s e))
    (state : ClockPC J×A) (r : Record n) (ok : P state.2) (rec : Q r) :
    ∀t∈((quotaMachine pr law).step state r).support,
      t.1=(afterOne state.1).2 ∧ P t.2 := by
  intro t h
  change t∈(PMF.map (fun w=>((afterOne state.1).2,w))
    (atEntries pr.enter (pr.offer (state.1.current.map Prod.fst) state.2 r) (afterOne state.1).1)).support at h
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨rfl,atEntries_preserves P _ enter _ _ (offer _ _ _ ok rec) _ hx⟩

/-- The reached controller exposes the right public window for every stream
prefix and stays within any verified physical-memory invariant. -/
theorem quota_trajectory {n : ℕ} {J A : Type} (pr : QuotaProgram n J A) (law : PMF (List (J×ℕ)))
    (P : A→Prop) (Q : Record n→Prop) (start : Supported P pr.start)
    (enter : ∀j s,P s→Supported P (pr.enter j s))
    (offer : ∀j s e,P s→Q e→Supported P (pr.offer j s e))
    (xs : List (Record n)) (inputs : ∀r∈xs,Q r) :
    ∀t∈((quotaMachine pr law).read (quotaMachine pr law).start xs).support,
      P t.2 ∧ ∃plan∈law.support,t.1=clockAt plan xs.length := by
  let M := quotaMachine pr law
  have seed : ∀s∈M.start.support,P s.2 ∧ ∃plan∈law.support,s.1=clockAt plan 0 := by
    intro s hs
    change s∈(law.bind _).support at hs
    obtain ⟨plan,hp,ks⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ks
    exact ⟨atEntries_preserves P _ enter _ _ start z hz,plan,hp,rfl⟩
  have run (ys : List (Record n)) (i : ℕ) (p : PMF M.State)
      (good : ∀s∈p.support,P s.2 ∧ ∃plan∈law.support,s.1=clockAt plan i)
      (input : ∀r∈ys,Q r) :
      ∀t∈(M.read p ys).support,P t.2 ∧ ∃plan∈law.support,t.1=clockAt plan (i+ys.length) := by
    induction ys generalizing i p with
    | nil => simpa only [OnePass.read,List.foldl_nil,List.length_nil,Nat.add_zero] using good
    | cons x tail ih =>
      have next : ∀s∈(p.bind (fun st=>M.step st x)).support,
          P s.2 ∧ ∃plan∈law.support,s.1=clockAt plan (i+1) := by
        intro s h
        obtain ⟨z,hz,hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
        obtain ⟨pz,plan,hp,cp⟩ := good z hz
        obtain ⟨eq,ps⟩ := payload_one pr law P Q enter offer z x pz (input _ List.mem_cons_self) s hs
        exact ⟨ps,plan,hp,by rw [eq,cp,clockAt]⟩
      have future := ih (i+1) _ next (fun r hr=>input r (List.mem_cons_of_mem _ hr))
      simpa only [OnePass.read,List.foldl_cons,List.length_cons,Nat.succ_add,Nat.add_succ, Nat.add_assoc,Nat.add_comm 1] using future
  simpa only [Nat.zero_add] using run xs 0 M.start seed inputs

end MatchingPTAS.Resources
