import MatchingPTAS.Stream
import MatchingPTAS.ResourceDecoder
import MatchingPTAS.ResourceStorage

/-! # A causal one-pass archive machine with enforced caps

Selectors can depend on the current retained state, copy index and current
physical record. All comparisons at EOF are implemented using the retained
records themselves. This is an archive controller; the acquisition subroutine
that supplies its selectors and additional estimation registers is separate.
-/
namespace MatchingPTAS.Resources

inductive Box (A : Type*) (cap : ℕ)
  | stopped
  | live (rows : List A) (limit : rows.length≤cap)

def Box.rows {A : Type*} {cap : ℕ} : Box A cap → List A
  | .stopped => []
  | .live rows _ => rows

def Box.offer {A : Type*} {cap : ℕ} (b : Box A cap) (x : A) : Box A cap :=
  match b with
  | .stopped => .stopped
  | .live rows _ => if h : rows.length<cap then .live (x::rows) (by simp;omega) else .stopped

theorem Box.rows_le {A : Type*} {cap : ℕ} (b : Box A cap) : b.rows.length ≤ cap := by
  cases b with
  | stopped => simp [Box.rows]
  | live _ limit => exact limit

theorem Box.offer_source {A : Type*} {cap : ℕ} (b : Box A cap) (x y : A) (h : y∈(b.offer x).rows) :
    y=x ∨ y∈b.rows := by
  cases b with
  | stopped => simp [Box.offer,Box.rows] at h
  | live rows limit =>
    dsimp [Box.offer] at h; split at h
    · exact List.mem_cons.mp h
    · simp [Box.rows] at h

/-- A full-input buffer is exact whenever the actual input length fits. -/
theorem Box.fullBuffer {A : Type*} (cap : ℕ) (xs old : List A) (bound : old.length+xs.length≤cap) :
    xs.foldl Box.offer (.live old (by omega) : Box A cap) =
      .live (xs.reverse++old) (by simp;omega) := by
  induction xs generalizing old with
  | nil => simp
  | cons x xs ih =>
    have h : old.length<cap := by simp at bound;omega
    simp only [List.foldl_cons,Box.offer,h,dif_pos]
    have next : (x::old).length+xs.length≤cap := by simp at bound ⊢;omega
    simpa using ih (x::old) next

variable {n k cap : ℕ}

abbrev Bank (n k cap : ℕ) := Fin k → Box (Record n) cap

def emptyBank (n k cap : ℕ) : Bank n k cap := fun _ => .live [] (by simp)

def bankWrite (select : Bank n k cap → Fin k → Record n → Bool) (bank : Bank n k cap)
    (r : Record n) : Bank n k cap :=
  fun j => if select bank j r then (bank j).offer r else bank j

theorem bank_sources (select : Bank n k cap → Fin k → Record n → Bool) (xs : List (Record n))
    (init : Bank n k cap) : ∀j,∀e∈((xs.foldl (bankWrite select) init) j).rows,
      e∈xs ∨ e∈(init j).rows := by
  induction xs generalizing init with
  | nil => simp
  | cons r xs ih =>
    intro j e he
    rcases ih (bankWrite select init r) j e he with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · unfold bankWrite at h; split at h
      · rcases Box.offer_source _ _ _ h with rfl|h
        · exact .inl List.mem_cons_self
        · exact .inr h
      · exact .inr h

def retained (bank : Bank n k cap) : List (Record n) := (List.finRange k).flatMap (fun j => (bank j).rows)

theorem retained_source (select : Bank n k cap → Fin k → Record n → Bool) (xs : List (Record n))
    {r : Record n} (h : r∈retained (xs.foldl (bankWrite select) (emptyBank n k cap))) : r ∈ xs := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  simpa [emptyBank,Box.rows] using bank_sources select xs (emptyBank n k cap) j r hj

def retainedGraph (bank : Bank n k cap) := ((retained bank).map Record.edge).toFinset

/-- A value lookup consults only records already retained; the default is used
only for absent edges. `units` converts the current block's physical weight
to its bounded integer value. -/
def retainedWeight (bank : Bank n k cap) (units : Record n → ℕ) (e : Edge n) : ℕ :=
  match (retained bank).find? (fun r => decide (r.edge=e)) with
  | some r => units r
  | none => 0

def finishBank (bank : Bank n k cap) (units : Record n → ℕ) (L W : ℕ) :=
  decode (retainedGraph bank) (retainedWeight bank units) L (W*n) ∅

/-- Deterministic transitions with the exact streaming-machine interface.
A deterministic selector may already include a fixed public random tape. -/
noncomputable def archiveMachine (select : Bank n k cap → Fin k → Record n → Bool)
    (units : Record n → ℕ) (L W : ℕ) : OnePass n where
  State := Bank n k cap
  start := PMF.pure (emptyBank n k cap)
  step := fun b r => PMF.pure (bankWrite select b r)
  finish := fun b => PMF.pure (finishBank b units L W)

theorem machine_read (select : Bank n k cap → Fin k → Record n → Bool) (units : Record n → ℕ)
    (L W : ℕ) (xs : List (Record n)) (b : Bank n k cap) :
    (archiveMachine select units L W).read (PMF.pure b) xs = PMF.pure (xs.foldl (bankWrite select) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (archiveMachine select units L W).read ((PMF.pure b).bind (fun s => PMF.pure (bankWrite select s x))) xs = _
    rw [PMF.pure_bind]
    exact ih _

theorem retained_weights (bank : Bank n k cap) (units : Record n→ℕ) (W : ℕ) (bound : ∀r∈retained bank,1≤units r ∧ units r≤W)
    (e : Edge n) (he : e∈retainedGraph bank) : 1≤retainedWeight bank units e ∧ retainedWeight bank units e≤W := by
  obtain ⟨r,hr,er⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have exists' : ((retained bank).find? (fun r => decide (r.edge=e))).isSome :=
    List.find?_isSome.mpr ⟨r,hr,by simpa using er⟩
  cases h : (retained bank).find? (fun r => decide (r.edge=e)) with
  | none => simp [h] at exists'
  | some r => simpa [retainedWeight,h] using bound r (List.mem_of_find?_eq_some h)

theorem archive_machine_decoder (a : ℝ) (ha : 0<a) (W : ℕ) (hW : 0<W) :
    ∃L : ℕ, ∀ (n k cap : ℕ) (select : Bank n k cap → Fin k → Record n → Bool)
      (units : Record n→ℕ) (xs : List (Record n)), (∀r∈xs,1≤units r ∧ units r≤W) →
      let b := xs.foldl (bankWrite select) (emptyBank n k cap)
      let M := finishBank b units L W
      Feasible (retainedGraph b) M ∧ M ⊆ (xs.map Record.edge).toFinset ∧
      ∀P,Feasible (retainedGraph b) P → (1-a)*(Improvement.value (retainedWeight b units) P:ℝ)
        ≤ Improvement.value (retainedWeight b units) M := by
  obtain ⟨L,decoder⟩ := bounded_decoder a ha W hW
  refine ⟨L,?_⟩
  intro n k cap select units xs wh
  let b := xs.foldl (bankWrite select) (emptyBank n k cap)
  have rb (r) (hr : r∈retained b) := wh r (retained_source select xs hr)
  obtain ⟨fe,qual⟩ := decoder n (retainedGraph b) (retainedWeight b units) (retained_weights b units W rb)
  refine ⟨fe,fun e he => ?_,qual⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (fe.1 he))
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,retained_source select xs hr,rfl⟩)

end MatchingPTAS.Resources
