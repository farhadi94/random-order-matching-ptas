import MatchingPTAS.CausalEagerHistory
import MatchingPTAS.CausalColumnIndependence
import MatchingPTAS.CausalInnerSeries

/-! At a training boundary the immutable old ticket columns determine the
terminal sparse graph contributed by all earlier rules. The identities of
the remaining original records suffice on the event of no box overflow. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b m : ℕ}

def promisedVotes (c : CopyCode n k cap b) (s : Frame n k cap b) (D : ℕ) (id : Edge n ↪ Fin m)
    (table : Fin m → EdgeTicket k D) (x : Record n) :=
  voteBits (c.candidate s.colors) s.policies x (fun j=>takeField D s.policies x j (table (id x.edge) j))

def preservesPrefix (c : CopyCode n k cap b) (cut : ℕ) : Op (Window k) (Record n) → Prop
  | .boundary w=>∀j : Fin k,j.val<cut → freezer w≠some (c.group j)
  | _=>True

def offeredRows : List (Op (Window k) (Record n)) → List (Record n)
  | []=>[]
  | .boundary _::ops=>offeredRows ops
  | .arrival _ x::ops=>x::offeredRows ops

def samePrefix (cut : ℕ) (s : Frame n k cap b) (B : Vector (Box (Record n) cap) k) (h : FullHistory n k cap b) : Prop :=
  ∀v,h.current=some v → v.colors=s.colors ∧ ∀j : Fin k,j.val<cut → v.policies[j.val]=s.policies[j.val] ∧ v.boxes[j.val]=B[j.val]

private theorem entry_fixed (c : CopyCode n k cap b) (w : Window k) (s t : Frame n k cap b)
    (can : t∈(enterWindow c w s).support) : t.colors=s.colors ∧ t.boxes=s.boxes := by
  cases w with
  | mark g | reference g i=>
    obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp can
    exact ⟨rfl,rfl⟩
  | candidates g i | degrees g i | close g i | freeze g i=>
    simp only [enterWindow,PMF.mem_support_pure_iff] at can
    subst t;exact ⟨rfl,rfl⟩

private theorem entry_step (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool) (cut : ℕ) (s : Frame n k cap b)
    (B : Vector (Box (Record n) cap) k) (h t : FullHistory n k cap b) (w : Window k)
    (frozen : preservesPrefix c cut (Op.boundary w)) (old : samePrefix cut s B h)
    (run : t∈(tracedOp c ok (Op.boundary w) h).support) : samePrefix cut s B t := by
  intro v hit
  have proj : t.current∈(opStep (copyProgram c (PMF.pure h.colors) ok) (Op.boundary w) h.current).support := by
    rw [←traced_op_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨t,run,rfl⟩
  rw [hit] at proj
  cases before : h.current with
  | none=>simp [before,opStep,copyProgram] at proj
  | some u=>
    rw [before] at proj
    obtain ⟨new,hnew,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp proj
    by_cases pass : ok new <;> simp [pass] at eq
    subst new
    have ⟨col,box⟩:=entry_fixed c w u v hnew
    have prior:=old u before
    refine ⟨col.trans prior.1,?_⟩
    intro j hj
    exact ⟨(other_policies c w u v hnew j (frozen j hj)).trans (prior.2 j hj).1,box ▸ (prior.2 j hj).2⟩

private theorem arrival_step (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool) (D cut : ℕ) (s : Frame n k cap b)
    (B : Vector (Box (Record n) cap) k) (h t : FullHistory n k cap b) (w : Option (Window k)) (x : Record n)
    (row : EdgeTicket k D) (causal : readsEarlier (c.candidate s.colors)) (old : samePrefix cut s B h)
    (run : t∈(ticketArrival c ok D (.arrival w x) h row).support) :
    samePrefix cut s (saveVotes B (voteBits (c.candidate s.colors) s.policies x (fun j=>takeField D s.policies x j (row j))) x) t := by
  intro v hit
  cases before : h.current with
  | none=>
    simp [ticketArrival,before] at run
    subst t
    simp [recordEvent] at hit
  | some u=>
    let bits:=voteBits (c.candidate u.colors) u.policies x (fun j=>takeField D u.policies x j (row j))
    let state:=applyPhysical c w u bits x
    have eq : t=recordEvent h (.arrival w x) [] (some bits) (if ok state then some state else none) :=
      by simpa only [ticketArrival,before,PMF.mem_support_pure_iff] using run
    subst t
    change (if ok state then some state else none)=some v at hit
    by_cases pass : ok state <;> simp [pass] at hit
    subst v
    have prior:=old u before
    have stable:=older_tickets_preserved D cut (c.candidate s.colors) causal u.policies s.policies x row row
      (fun j hj=>(prior.2 j hj).1) (fun _ _=>rfl)
    have agree : bitAgree cut bits (voteBits (c.candidate s.colors) s.policies x (fun j=>takeField D s.policies x j (row j))) := by
      dsimp only [bits];rw [prior.1];exact stable
    have same:=freeze_fields c w u bits x
    refine ⟨same.1.trans prior.1,?_⟩
    intro j hj
    refine ⟨same.2 ▸ (prior.2 j hj).1,?_⟩
    change (applyPhysical c w u bits x).boxes[j.val]=_
    rw [physical_boxes]
    simp only [saveVotes,Vector.getElem_ofFn,agree j hj,(prior.2 j hj).2]

theorem unchanged_prefix_slots (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool)
    (D cut : ℕ) (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D) (s : Frame n k cap b)
    (causal : readsEarlier (c.candidate s.colors)) (ops : List (Op (Window k) (Record n)))
    (frozen : ∀op∈ops,preservesPrefix c cut op) (B : Vector (Box (Record n) cap) k)
    (h out : FullHistory n k cap b) (prior : samePrefix cut s B h)
    (can : out∈(fixedOps (tracedOp c ok) (ticketArrival c ok D) t (ops.map (keyOp id)) h).support) :
    samePrefix cut s (advance B (promisedVotes c s D id t) (offeredRows ops)) out := by
  induction ops generalizing B h with
  | nil=>simp [fixedOps] at can;subst out;exact prior
  | cons op ops ih=>
    have safe (u) (hu : u∈ops) := frozen u (List.mem_cons_of_mem _ hu)
    cases op with
    | boundary w=>
      obtain ⟨v,hv,next⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
      exact ih safe B v (entry_step c ok cut s B h v w (frozen _ List.mem_cons_self) prior hv) next
    | arrival w x=>
      obtain ⟨v,hv,next⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
      exact ih safe _ v (arrival_step c ok D cut s B h v w x (t (id x.edge)) causal prior hv) next

private theorem tagged_prefix_row {x : Record n} (B : Vector (Box (Record n) cap) k) (cut : ℕ) :
    x∈maskRows B (fun mask _=>beforeHit cut mask) ↔ ∃j : Fin k,j.val<cut ∧ x∈B[j.val].rows := by
  simp only [maskRows,List.mem_filter,before_iff,knownTags,Vector.getElem_ofFn,decide_eq_true_eq]
  constructor
  · exact And.right
  · rintro ⟨j,early,hit⟩;exact ⟨(sourceRows_iff _ _).mpr ⟨j,hit⟩,j,early,hit⟩

theorem prefix_ext (cut : ℕ) (B C : Vector (Box (Record n) cap) k)
    (old : ∀j : Fin k,j.val<cut → B[j.val]=C[j.val]) : prefixGraph B cut=prefixGraph C cut := by
  unfold prefixGraph
  congr 1;ext x
  simp only [List.mem_toFinset,tagged_prefix_row]
  apply exists_congr;intro j
  exact and_congr_right (fun hj=>by rw [old j hj])

theorem prospective_prefix_graph (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool)
    (D cut : ℕ) (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D)
    (s : Frame n k cap b) (h out : FullHistory n k cap b) (beg : h.current=some s)
    (causal : readsEarlier (c.candidate s.colors)) (ops : List (Op (Window k) (Record n)))
    (frozen : ∀op∈ops,preservesPrefix c cut op)
    (can : out∈(fixedOps (tracedOp c ok) (ticketArrival c ok D) t (ops.map (keyOp id)) h).support)
    (last : Frame n k cap b) (alive : out.current=some last)
    (fitsOld : fits (votesOf (promisedVotes c s D id t)) (bankOf s.boxes) (offeredRows ops))
    (unseen : ∀x∈offeredRows ops,x∉sourceRows s.boxes) :
    prefixGraph last.boxes cut=edgeSet ((maskRows s.boxes (fun mask _=>beforeHit cut mask)).toFinset ∪
      (offeredRows ops).toFinset.filter (fun x=>beforeHit cut (promisedVotes c s D id t x))) := by
  let f:=promisedVotes c s D id t
  have prior : samePrefix cut s s.boxes h := by intro v eq;rw [beg] at eq;cases eq;exact ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
  have next:=unchanged_prefix_slots c ok D cut id t s causal ops frozen s.boxes h out prior can last alive
  rw [prefix_ext cut _ _ (fun j hj=>(next.2 j hj).2)]
  unfold prefixGraph
  rw [exact_mask_prefix _ _ _ fitsOld unseen _ (fun x h=>by
     obtain ⟨j,_,yes⟩:=(before_iff _ _).mp h
     exact ⟨j,yes⟩)]

end MatchingPTAS.CausalCall
