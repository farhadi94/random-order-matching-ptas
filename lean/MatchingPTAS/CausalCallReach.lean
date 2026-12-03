import MatchingPTAS.CausalCallSchedule

/-! Reachability comes from the actual known-length OnePass machine:
recover the supported original quota draw, its chronological list of
opened windows, and the supported initial public colors from every
supported surviving state. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b : ℕ}

def opened (plan : List (Window k×ℕ)) : ℕ→List (Window k)
  | 0=>(Resources.advance plan).1
  | i+1=>opened plan i ++ (afterOne (clockAt plan i)).1

private theorem starts_split (p : List (Window k×ℕ)) :
    (Resources.advance p).1 ++ (Resources.advance p).2.tail.map Prod.fst=p.map Prod.fst := by
  induction p with
  | nil=>rfl
  | cons pair tail ih=>
    obtain ⟨j,a⟩:=pair
    cases a <;> simp [Resources.advance,ih]

private theorem step_split (pc : ClockPC (Window k)) :
    (afterOne pc).1++(afterOne pc).2.tail.map Prod.fst=pc.tail.map Prod.fst := by
  rcases pc with ⟨_|⟨_,_|i⟩,tail⟩ <;> simp [afterOne,starts_split]

theorem opened_schedule (p : List (Window k×ℕ)) (i : ℕ) :
    opened p i++(clockAt p i).tail.map Prod.fst=p.map Prod.fst := by
  induction i with
  | zero=>exact starts_split p
  | succ i ih=>simpa only [opened,clockAt,List.append_assoc,step_split] using ih

private theorem guarded_map {A B : Type} (p : PMF A) (f : A→B) (ok : B→Bool)
    (s : B) (h : some s∈(p.map (fun x=>if ok (f x) then some (f x) else none)).support) :
    ∃x∈p.support,f x=s := by
  obtain ⟨x,hx,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  by_cases good : ok (f x) <;> simp [good] at eq
  exact ⟨x,hx,eq⟩

private theorem entry_reach (cfg : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (ok : Frame n k cap b→Bool) (ws : List (Window k)) (prior : PMF (Option (Frame n k cap b)))
    (s : Frame n k cap b) (possible : some s∈(atEntries (copyProgram cfg colors ok).enter prior ws).support) :
    ∃old, some old∈prior.support ∧ ∀ start past,Reach cfg start past old→Reach cfg start (past++ws) s := by
  induction ws generalizing prior with
  | nil=>exact ⟨s,possible,fun _ _ h=>by simpa using h⟩
  | cons w rest ih=>
    obtain ⟨v,hv,cont⟩:=ih (prior.bind ((copyProgram cfg colors ok).enter w)) possible
    obtain ⟨old,hOld,entry⟩:=(PMF.mem_support_bind_iff _ _ _).mp hv
    cases old with
    | none=>simp [copyProgram] at entry
    | some old=>
      obtain ⟨v',legal,eq⟩:=guarded_map (enterWindow cfg w old) id ok v entry
      subst v
      refine ⟨old,hOld,?_⟩
      intro start p hp
      simpa [List.append_assoc] using cont start (p++[w]) (Reach.boundary hp w legal)

theorem physical_reachable (cfg : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (ok : Frame n k cap b→Bool) (quotas : PMF (List (Window k×ℕ))) (xs : List (Record n))
    (pc : ClockPC (Window k)) (s : Frame n k cap b) :
    let M:=knownCopy cfg colors ok quotas
    (pc,some s)∈(M.read M.start xs).support →
    ∃p∈quotas.support,∃χ∈colors.support,pc=clockAt p xs.length ∧
      Reach cfg (emptyFrame χ) (opened p xs.length) s := by
  intro M possible
  induction xs using List.reverseRecOn generalizing pc s with
  | nil=>
    obtain ⟨p,hp,h⟩:=(PMF.mem_support_bind_iff _ _ _).mp possible
    obtain ⟨fr,hs,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp h
    have hpc := congrArg Prod.fst eq
    have hfr := congrArg Prod.snd eq
    change fr=some s at hfr
    subst fr
    obtain ⟨old,oldState,arrive⟩:=entry_reach cfg colors ok _ _ s hs
    obtain ⟨χ,hχ,eq⟩:=guarded_map colors (fun χ=>emptyFrame χ) ok old oldState
    subst old
    exact ⟨p,hp,χ,hχ,hpc.symm,by simpa [opened] using arrive (emptyFrame χ) [] Reach.init⟩
  | append_singleton xs x ih=>
    rw [OnePass.read_append] at possible
    obtain ⟨⟨oldPC,old⟩,prior,h⟩:=(PMF.mem_support_bind_iff _ _ _).mp possible
    obtain ⟨cur,hcur,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp h
    have hpc := congrArg Prod.fst eq
    have hfr := congrArg Prod.snd eq
    change cur=some s at hfr
    subst cur
    obtain ⟨v,hv,arrive⟩:=entry_reach cfg colors ok _ _ s hcur
    cases old with
    | none=>simp [copyProgram] at hv
    | some old=>
      obtain ⟨v',hOffer,hv'⟩:=guarded_map (offerWindow cfg _ old x) id ok v hv
      subst v
      obtain ⟨bits,_,born⟩:=(PMF.mem_support_map_iff _ _ _).mp hOffer
      subst v'
      obtain ⟨p,hp,χ,hχ,prevPC,prev⟩:=ih oldPC old prior
      subst oldPC
      refine ⟨p,hp,χ,hχ,?_,?_⟩
      · simpa [clockAt] using hpc.symm
      · simpa [opened] using arrive _ _ (Reach.arrival prev _ bits x)

/-- In the actual scheduled machine, a pending future group has no prior
vote. In particular its private original-label ticket columns have never
contributed to any earlier suffix vote. -/
theorem pending_unused (I D : ℕ) (pos : 0<D) (N : Fin k→ℕ) (base : CopyCode n k cap b)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool)
    (colors : PMF (Vector (Finset (Fin n)) b)) (ok : Frame n k cap b→Bool)
    (quotas : PMF (List (Window k×ℕ))) (schedule : ∀p∈quotas.support,p.map Prod.fst=windows I D N)
    (xs : List (Record n)) (pc : ClockPC (Window k)) (s : Frame n k cap b)
    (g : Fin k) (stage block : ℕ) (aligned : g.val=block*D)
    (future : Window.freeze g stage ∈ pc.tail.map Prod.fst) :
    let cfg := configured D base pub
    let M := knownCopy cfg colors ok quotas
    (pc,some s)∈(M.read M.start xs).support →
      (∀j : Fin k,g.val≤j.val→s.policies[j.val]=none) ∧
      ∀ t u : Fin k→Bool,(∀j : Fin k,j.val<g.val→t j=u j) → ∀x : Record n,
        voteBits (cfg.candidate s.colors) s.policies x t=voteBits (cfg.candidate s.colors) s.policies x u := by
  intro cfg M h
  obtain ⟨p,hp,χ,_,clock,run⟩:=physical_reachable cfg colors ok quotas xs pc s h
  obtain ⟨gap,tail,rest⟩:=List.append_of_mem future
  have timeline := opened_schedule p xs.length
  rw [←clock,rest,schedule p hp] at timeline
  have before := chronological_prefix I D N (opened p xs.length) gap tail g stage timeline.symm
  have off (j : Fin k) (late : LE.le g.val j.val) : s.policies[j.val]=none := by
    rw [aligned] at late
    exact future_untrained D pos base pub χ block run (fun i hi=>aligned ▸ before i hi) j late
  exact ⟨off,fun t u same x=>untrained_tickets_irrelevant _ _ _ off t u same x⟩

end MatchingPTAS.CausalCall
