import MatchingPTAS.CausalCallReach
import MatchingPTAS.ResourceClockTrace

/-! Changing pre-generated color rows that are ignored by already active
callbacks leaves the physical past, including its sparse boxes, unchanged
in distribution. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b : ℕ}

def recolor (χ : Vector (Finset (Fin n)) b) (s : Frame n k cap b) := {s with colors:=χ}

private theorem group_agreement {A : Type*} (c : CopyCode n k cap b) (g : Fin k) (v : Vector A k)
    (f f' : Fin k → A → A) (agree : ∀j,c.group j=g → f j (v[j.val])=f' j (v[j.val])) :
    groupMap c g v f=groupMap c g v f' := by
  apply Vector.ext
  intro i hi
  let j : Fin k:=⟨i,hi⟩
  change (groupMap c g v f)[j.val]=(groupMap c g v f')[j.val]
  by_cases h : c.group j=g <;> simp [groupMap,h,agree]

theorem old_votes_recolor (c : CopyCode n k cap b) (s : Frame n k cap b) (χ : Vector (Finset (Fin n)) b)
    (x : Record n) (old : ∀j, s.policies[j.val]≠none → ∀bits,c.candidate s.colors j bits x=c.candidate χ j bits x) :
    voteSet (c.candidate s.colors) c.prefixRates s.policies x=voteSet (c.candidate χ) c.prefixRates s.policies x := by
  have agree (j) (bits) : voteOne (c.candidate s.colors) c.prefixRates s.policies x bits j=
      voteOne (c.candidate χ) c.prefixRates s.policies x bits j := by
    cases pol : s.policies[j.val] with
    | none=>simp [voteOne,pol]
    | some v=>simp [voteOne,pol,old j (by simp [pol]) bits]
  unfold voteSet
  simp_rw [agree]

def entryReads (c : CopyCode n k cap b) (s : Frame n k cap b) (χ : Vector (Finset (Fin n)) b) :
    Window k → Prop
  | .candidates g i=>∀j,c.group j=g → c.score s.colors s.censors s.boxes j i=c.score χ s.censors s.boxes j i
  | _=>True

def groupReads (c : CopyCode n k cap b) (s : Frame n k cap b) (χ : Vector (Finset (Fin n)) b)
    (x : Record n) : Option (Window k) → Prop
  | some (.candidates g _) | some (.degrees g _)=>∀j,c.group j=g → ∀bits,c.candidate s.colors j bits x=c.candidate χ j bits x
  | _=>True

theorem entry_recolor (c : CopyCode n k cap b) (w : Window k) (s : Frame n k cap b)
    (χ : Vector (Finset (Fin n)) b) (reads : entryReads c s χ w) :
    (enterWindow c w s).map (recolor χ)=enterWindow c w (recolor χ s) := by
  cases w with
  | mark g | reference g i=>rw [enterWindow,PMF.map_comp];rfl
  | degrees g i | close g i | freeze g i=>simp [enterWindow,PMF.pure_map,recolor]
  | candidates g i=>
    dsimp only [entryReads] at reads
    let f:=fun colors j (prior : WorkSlot n cap)=>openCandidates i (c.score colors s.censors s.boxes j i) prior
    have eq : groupMap c g s.scratch (f s.colors)=groupMap c g s.scratch (f χ) :=
      group_agreement _ _ _ _ _ (fun j active=>by simp only [f,reads j active])
    simp only [enterWindow,PMF.pure_map,recolor]
    change PMF.pure {s with colors:=χ,scratch:=groupMap c g s.scratch (f s.colors)}=
      PMF.pure {s with colors:=χ,scratch:=groupMap c g s.scratch (f χ)}
    rw [eq]

theorem physical_recolor (c : CopyCode n k cap b) (w : Option (Window k)) (s : Frame n k cap b)
    (χ : Vector (Finset (Fin n)) b) (bits : Vector Bool k) (x : Record n) (active : groupReads c s χ x w) :
    recolor χ (applyPhysical c w s bits x)=applyPhysical c w (recolor χ s) bits x := by
  cases w with
  | none=>rfl
  | some win=>
    cases win with
    | mark g=>simp only [Function.comp_apply,applyPhysical];split <;> rfl
    | reference g i | close g i | freeze g i=>rfl
    | candidates g i | degrees g i=>
      dsimp only [groupReads] at active
      let f:=fun colors j (prior : WorkSlot n cap)=>onArrival prior (c.candidate colors j bits x) x
      have eq : groupMap c g s.scratch (f s.colors)=groupMap c g s.scratch (f χ) :=
        group_agreement _ _ _ _ _ (fun j hj=>by simp only [f,active j hj])
      dsimp only [Function.comp_apply,applyPhysical,recolor]
      change {s with colors:=χ,boxes:=saveVotes s.boxes bits x,scratch:=groupMap c g s.scratch (f s.colors)}=
        {s with colors:=χ,boxes:=saveVotes s.boxes bits x,scratch:=groupMap c g s.scratch (f χ)}
      rw [eq]

theorem record_recolor (c : CopyCode n k cap b) (w : Option (Window k)) (s : Frame n k cap b)
    (χ : Vector (Finset (Fin n)) b) (x : Record n)
    (old : ∀j,s.policies[j.val]≠none → ∀bits,c.candidate s.colors j bits x=c.candidate χ j bits x)
    (active : groupReads c s χ x w) :
    (offerWindow c w s x).map (recolor χ)=offerWindow c w (recolor χ s) x := by
  unfold offerWindow
  rw [PMF.map_comp,old_votes_recolor c s χ x old]
  congr 1; funext bits
  exact physical_recolor c w s χ bits x active

end MatchingPTAS.CausalCall
