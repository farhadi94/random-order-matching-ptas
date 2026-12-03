import MatchingPTAS.SamplingCapacitySets
import MatchingPTAS.ResourceCapPath

/-! Storage invariants on live prefixes, independent of the final state.
Every buffered reference is already in an earlier permanent slot. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

def StoredBefore (B : Vector (Box (Record n) cap) k) (d : ℕ) (x : Record n) : Prop :=
  ∃j : Fin k,j.val<d ∧ x∈B[j.val].rows

structure BankState (G : GraphInput n) (B : Vector (Box (Record n) cap) k) (U : Finset (Record n)) : Prop where
  input : U⊆G.records
  simple : ∀j : Fin k,B[j.val].rows.Nodup
  held : ∀j : Fin k,∀x∈B[j.val].rows,x∈G.records ∧ x∉U

def BufferState (c : CopyCode n k cap b) (s : Frame n k cap b) :=
  ∀(j : Fin k) p buf,s.scratch[j.val]=.reference p buf →
    buf.rows.Nodup ∧ ∀x∈buf.rows,StoredBefore s.boxes (c.group j).val x

theorem BankState.next {G : GraphInput n} {B : Vector (Box (Record n) cap) k} {U : Finset (Record n)}
    (s : BankState G B U) (v : Record n→Vector Bool k) (x : Record n) (unread : x∈U)
    (live : ∀j : Fin k,isStopped B[j.val]=false) (room : ∀j : Fin k,(v x)[j.val]=true→B[j.val].rows.length<cap) :
    BankState G (saveVotes B (v x) x) (U.erase x) := by
  have rows (j : Fin k):=(saved_rows_eq B v j x (live j) (room j))
  refine ⟨(erase_subset ..).trans s.input,?_,?_⟩
  · intro j;rw [rows]
    split
    · exact List.nodup_cons.mpr ⟨fun h=>(s.held j x h).2 unread,s.simple j⟩
    · exact s.simple j
  · intro j y hy
    rw [rows] at hy
    have prior (h : y∈B[j.val].rows) : y∈G.records ∧ y∉U.erase x:=
      ⟨(s.held j y h).1,fun z=>(s.held j y h).2 (mem_erase.mp z).2⟩
    split at hy
    · rcases List.mem_cons.mp hy with rfl|old;exact ⟨s.input unread,by simp⟩;exact prior old
    · exact prior hy

theorem BankState.room {G : GraphInput n} {B : Vector (Box (Record n) cap) k} {U : Finset (Record n)}
    (s : BankState G B U) (v : Record n→Vector Bool k) (size : ∀j,(slotRecords B v U j).card<cap)
    (j : Fin k) : B[j.val].rows.length<cap:=by
  have sub : B[j.val].rows.toFinset⊆slotRecords B v U j:=subset_union_left
  rw [←List.toFinset_card_of_nodup (s.simple j)];exact (card_le_card sub).trans_lt (size j)

theorem BankState.slot_input {G : GraphInput n} {B : Vector (Box (Record n) cap) k} {U : Finset (Record n)}
    (s : BankState G B U) (v : Record n→Vector Bool k) (j : Fin k) : slotRecords B v U j⊆G.records := by
  intro x h;rcases mem_union.mp h with old|future
  · exact (s.held j x (List.mem_toFinset.mp old)).1
  · exact s.input (mem_filter.mp future).1

theorem StoredBefore.in_tagged {B : Vector (Box (Record n) cap) k} {d : ℕ} {x : Record n}
    (h : StoredBefore B d x) (v : Record n→Vector Bool k) (U : Finset (Record n)) : x∈tagged B v d U:=by
  obtain ⟨j,jd,had⟩:=h
  rw [tagged_as_slots];exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,jd⟩,mem_union_left _ (List.mem_toFinset.mpr had)⟩

theorem BufferState.room {c : CopyCode n k cap b} {s : Frame n k cap b} (clean : BufferState c s)
    (v : Record n→Vector Bool k) (U : Finset (Record n)) (small : ∀j : Fin k,(tagged s.boxes v (c.group j).val U).card<cap)
    (j : Fin k) (p : SamplingDriver.State n) (buf : Box (Record n) cap) (on : s.scratch[j.val]=.reference p buf) :
    buf.rows.length<cap := by
  obtain ⟨distinct,held⟩:=clean j p buf on
  have inc : buf.rows.toFinset⊆tagged s.boxes v (c.group j).val U:=fun x mem=>(held x (List.mem_toFinset.mp mem)).in_tagged v U
  rw [←List.toFinset_card_of_nodup distinct]
  exact (card_le_card inc).trans_lt (small j)

theorem stored_after {B : Vector (Box (Record n) cap) k} {x : Record n} (v : Record n→Vector Bool k)
    (live : ∀j : Fin k,isStopped B[j.val]=false) (room : ∀j : Fin k,(v x)[j.val]=true→B[j.val].rows.length<cap)
    {d : ℕ} {y : Record n} (old : StoredBefore B d y) : StoredBefore (saveVotes B (v x) x) d y := by
  obtain ⟨j,jd,had⟩:=old
  refine ⟨j,jd,?_⟩
  rw [saved_rows_eq B v j x (live j) (room j)];split <;> simp_all

theorem stored_now {B : Vector (Box (Record n) cap) k} {x : Record n} (v : Record n→Vector Bool k)
    (live : ∀j : Fin k,isStopped B[j.val]=false) (room : ∀j : Fin k,(v x)[j.val]=true→B[j.val].rows.length<cap)
    {d : ℕ} (hit : beforeHit d (v x)=true) : StoredBefore (saveVotes B (v x) x) d x := by
  obtain ⟨j,jd,yes⟩:=(before_iff ..).mp hit
  refine ⟨j,jd,?_⟩;rw [saved_rows_eq B v j x (live j) (room j),if_pos yes];simp

end MatchingPTAS.CausalCall
