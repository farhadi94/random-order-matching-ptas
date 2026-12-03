import MatchingPTAS.CausalMasterSuffix
import MatchingPTAS.SamplingFrozenCallback
import MatchingPTAS.CausalRichRisk

/-! Chronological certificates on a single rich stream. The certificate
uses the journal only through the slot's marking and freezing boundaries,
with previously trained private votes applied to the known unordered
unread set. No future state or future slot is inspected. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength LocalPatterns PriceRound Acquisition Finset Sampling
open scoped Classical
variable {n k cap b m D : ℕ}

def unreadAt (G : GraphInput n) (past : List (PhysicalEvent n k cap b)) :=
  G.records \ (past.flatMap eventRows).toFinset

structure SlotCertificate (n : ℕ) where
  candidates : Finset (Edge n)
  eligible : Finset (Fin n)
  selected : Finset (Edge n)

def SlotCertificate.passes (a : SlotCertificate n) (r limit : ℕ) (γ : ℚ) :=
  a.selected.card≤limit ∧ (benchmark a.candidates a.eligible:ℚ)/33-3*γ*r <
    optimumWeight (LoadTransfer.internalEdges a.selected a.eligible) (fun _=>1)

def atFreeze (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (g j : Fin k) (recipe : TestRecipe k b) (w : Edge n→ℕ)
    (entry exit : Frame n k cap b) (before after : Finset (Record n)) : SlotCertificate n :=
  let K:=fixedReference c D g.val entry id tab before
  let H:=fixedReference c D recipe.oldStart entry id tab before
  let old:=clear entry.censors[recipe.oldCensor.val] H
  let rule:=frozenAnswer recipe w (markSide entry.colors recipe.cut) (recipe.seedBits.map (markSide entry.colors)) old
  let eligible:=univ.filter (fun v=>answer (acquisitionRadius recipe) recipe.newCutoff (clear exit.censors[g.val] K) v (rule v)=1)
  ⟨edgeSet (before.filter (fun x=>frozenGate c entry D id tab j x)),eligible,
    edgeSet (after.filter (fun x=>(promisedVotes c exit D id tab x)[j.val]))⟩

def findWindow (w : Window k) : List (PhysicalEvent n k cap b)→Option (List (PhysicalEvent n k cap b)×PhysicalEvent n k cap b×List (PhysicalEvent n k cap b))
  | []=>none
  | e::xs=>if e.step=.boundary w then some ([],e,xs) else (findWindow w xs).map (fun y=>(e::y.1,y.2))

theorem find_boundary (w : Window k) (pre : List (PhysicalEvent n k cap b)) (e : PhysicalEvent n k cap b)
    (rest : List (PhysicalEvent n k cap b)) (first : ∀t∈pre,t.step≠.boundary w) (atW : e.step=.boundary w) :
    findWindow w (pre++e::rest)=some (pre,e,rest) := by
  induction pre with
  | nil=>simp [findWindow,atW]
  | cons a xs ih=>
    simp only [List.cons_append,findWindow,if_neg (first a List.mem_cons_self)]
    rw [ih (fun t h=>first t (List.mem_cons_of_mem _ h))]
    rfl

def recordedCertificate (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m)
    (g j : Fin k) (N : ℕ) (recipe : TestRecipe k b) (w : Edge n→ℕ) (z : Master n k cap b m D) :
    Option (SlotCertificate n) := do
  let (pre,mark,tail)←findWindow (.mark g) z.2.reverseEvents.reverse
  let (mid,finish,_)←findWindow (.freeze g N) tail
  let entry←mark.before
  let exit←finish.afterFrame
  return atFreeze c id z.1 g j recipe w entry exit (unreadAt G pre) (unreadAt G (pre++mark::mid))

def freezeFault (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m)
    (g j : Fin k) (N : ℕ) (recipe : TestRecipe k b) (w : Edge n→ℕ) (r limit : ℕ) (γ : ℚ) :
    Set (Master n k cap b m D) := fun z=>
  ∃cert,recordedCertificate G c id g j N recipe w z=some cert ∧ ¬cert.passes r limit γ

theorem certificate_at (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m)
    (g j : Fin k) (N : ℕ) (recipe : TestRecipe k b) (w : Edge n→ℕ) (z : Master n k cap b m D)
    (pre mid later : List (PhysicalEvent n k cap b)) (mark finish : PhysicalEvent n k cap b) (entry exit : Frame n k cap b)
    (log : z.2.reverseEvents.reverse=pre++mark::(mid++finish::later))
    (noMark : ∀e∈pre,e.step≠.boundary (.mark g)) (atMark : mark.step=.boundary (.mark g))
    (noFreeze : ∀e∈mid,e.step≠.boundary (.freeze g N)) (atEnd : finish.step=.boundary (.freeze g N))
    (enter : mark.before=some entry) (leave : finish.afterFrame=some exit) :
    recordedCertificate G c id g j N recipe w z=some
      (atFreeze c id z.1 g j recipe w entry exit (unreadAt G pre) (unreadAt G (pre++mark::mid))) := by
  simp [recordedCertificate,log,find_boundary _ pre mark _ noMark atMark,find_boundary _ mid finish _ noFreeze atEnd,enter,leave]

theorem selected_at_freeze (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (g j : Fin k) (recipe : TestRecipe k b) (w : Edge n→ℕ) (entry exit : Frame n k cap b)
    (before after : Finset (Record n)) (d : Departure n) (set : exit.policies[j.val]=some d)
    (causal : readsEarlier (c.candidate exit.colors)) (input : Input n) (hash : Edge n→Bool)
    (bit : ∀e,tab (id e) j (indexRule D d e)=hash e)
    (gate : edgeSet (after.filter (fun x=>frozenGate c exit D id tab j x))=input.suffix.toFinset) :
    (atFreeze c id tab g j recipe w entry exit before after).selected=rawSelected input hash := by
  have hit (x : Record n) : (promisedVotes c exit D id tab x)[j.val]=(frozenGate c exit D id tab j x && hash x.edge):=by
    have a:=own_ticket D (c.candidate exit.colors) causal exit.policies x (tab (id x.edge)) j d set
    change (promisedVotes c exit D id tab x)[j.val]=(frozenGate c exit D id tab j x && takeField D exit.policies x j (tab (id x.edge) j)) at a
    simpa only [takeField,set,bit] using a
  unfold rawSelected;rw [←gate]
  change edgeSet (after.filter (fun x=>(promisedVotes c exit D id tab x)[j.val]))=_
  ext e;simp only [edgeSet,mem_image,mem_filter,hit,Bool.and_eq_true]
  constructor
  · rintro ⟨x,⟨present,accepted,yes⟩,rfl⟩;exact ⟨⟨x,⟨present,accepted⟩,rfl⟩,yes⟩
  · rintro ⟨⟨x,⟨present,accepted⟩,rfl⟩,yes⟩;exact ⟨x,⟨present,accepted,yes⟩,rfl⟩

theorem promise_from_suffix (a : SlotCertificate n) (J : Finset (Edge n)) (F : Finset (Fin n)) (hard r limit : ℕ)
    (γ : ℚ) (input : Input n) (hash : Edge n→Bool)
    (sources : a.candidates=J) (mask : a.eligible=F) (equal : a.selected=rawSelected input hash)
    (safe : suffixSafe input F hard (limit+1) ((benchmark J F:ℚ)/33-3*γ*r) hash) :
    a.passes r limit γ := by
  have sub : returned hard input hash⊆rawSelected input hash:=by
    intro e hx;unfold returned at hx;rw [archive_exact] at hx
    split at hx
    · exact hx
    · simp at hx
  have mono : LoadTransfer.internalEdges (returned hard input hash) F ⊆ LoadTransfer.internalEdges (rawSelected input hash) F :=
    filter_subset_filter _ sub
  let P:=optimumMatching (LoadTransfer.internalEdges (returned hard input hash) F) (fun _=>1)
  have feas:=((optimumMatching_spec (LoadTransfer.internalEdges (returned hard input hash) F) (fun _=>1)).1)
  have larger:=((optimumMatching_spec (LoadTransfer.internalEdges (rawSelected input hash) F) (fun _=>1)).2 P ⟨feas.1.trans mono,feas.2⟩)
  unfold SlotCertificate.passes;rw [sources,mask,equal]
  exact ⟨Nat.lt_succ_iff.mp safe.2.1,safe.1.trans_le larger⟩

end MatchingPTAS.CausalCall
