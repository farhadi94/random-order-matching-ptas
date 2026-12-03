import MatchingPTAS.ResourceSerialTags
import MatchingPTAS.ResourceSerialFilters
import MatchingPTAS.CausalCallLayout
import MatchingPTAS.ResourceWorkBudget

/-! The installed reference selector is an OR over the earlier tags.
Deduplication and tag tests compare the actual stored weighted records. -/
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {n k v cap b : ℕ}

def anyBit : List Bool→WithGates Bool
  | []=>⟨false,0⟩
  | x::xs=>let more:=anyBit xs;let ans:=gOr x more.result;⟨ans.result,more.gates+ans.gates⟩

theorem any_bit (xs : List Bool) : (anyBit xs).result=xs.any id ∧ (anyBit xs).gates=xs.length := by
  induction xs with
  | nil=>simp [anyBit]
  | cons x xs ih=>simp [anyBit,gOr,ih]

def beforeGate (m : ℕ) (tags : Vector Bool k) : WithGates Bool :=
  anyBit ((List.finRange k).map fun (j : Fin k)=>if j.val<m then tags[j.val] else false)

theorem before_gate (m : ℕ) (tags : Vector Bool k) :
    (beforeGate m tags).result=beforeHit m tags ∧ (beforeGate m tags).gates=k := by
  obtain ⟨value,cost⟩:=any_bit ((List.finRange k).map fun (j : Fin k)=>if j.val<m then tags[j.val] else false)
  constructor
  · rw [beforeGate,value];apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,beforeHit]
  · simpa [beforeGate] using cost

def dedupRecords (ids : n≤2^v) (B : ℕ) : List (Record n)→List (Record n)→ℕ→WithGates (List (Record n))
  | [],seen,spent=>⟨seen.reverse,spent⟩
  | x::xs,seen,spent=>
    let yes:=tagMember ids B x seen
    dedupRecords ids B xs (if yes.result then seen else x::seen) (spent+yes.gates)

theorem dedup_records {B} (ids : n≤2^v) (xs seen : List (Record n)) (spent L : ℕ)
    (bounded : ∀x∈xs,recordBound B x) (prior : ∀x∈seen,recordBound B x) (room : xs.length+seen.length≤L) :
    (dedupRecords ids B xs seen spent).result=List.eraseDupsBy.loop (· == ·) xs seen ∧
    (dedupRecords ids B xs seen spent).gates≤spent+xs.length*(L*(6*v+6*B+4)+1) := by
  induction xs generalizing seen spent with
  | nil=>simp [dedupRecords,List.eraseDupsBy.loop]
  | cons x xs ih=>
    have xb:=bounded x List.mem_cons_self
    obtain ⟨answer,bill⟩:=tag_member ids x seen xb prior
    have ready : (seen.any (x == ·))=decide (x∈seen):=by
      apply Bool.eq_iff_iff.mpr;simp [List.any_eq_true]
    let rest:=if x∈seen then seen else x::seen
    have bound : ∀y∈rest,recordBound B y:=by
      intro y hy;by_cases s:x∈seen
      · exact prior y (by simpa [rest,s] using hy)
      · rcases (by simpa [rest,s] using hy : y=x ∨ y∈seen) with rfl|h
        · exact xb
        · exact prior _ h
    have space : xs.length+rest.length≤L:=by
      dsimp [rest];split <;> simp_all only [List.length_cons] <;> omega
    obtain ⟨eq,cost⟩:=ih rest (spent+(tagMember ids B x seen).gates) (fun y hy=>bounded _ (List.mem_cons_of_mem _ hy)) bound space
    have one : (tagMember ids B x seen).gates≤L*(6*v+6*B+4)+1:=bill.trans (by gcongr; simp only [List.length_cons] at room;omega)
    simp only [dedupRecords,answer,decide_eq_true_eq,List.eraseDupsBy.loop,ready,List.length_cons,Nat.succ_mul]
    constructor
    · by_cases h:x∈seen <;> simpa [h,rest] using eq
    · apply cost.trans
      exact (Nat.add_le_add_right (Nat.add_le_add_left one _) _).trans_eq (by ring)

def refGate (ids : n≤2^v) (B : ℕ) (boxes : Vector (Box (Record n) cap) k) (g : Fin k)
    (x : Record n) : WithGates Bool :=
  let tags:=archiveTags ids B boxes x
  let keep:=beforeGate g.val tags.1
  ⟨keep.result,tags.2+keep.gates⟩

def replayReference (ids : n≤2^v) (B : ℕ) (boxes : Vector (Box (Record n) cap) k) (g : Fin k) :
    WithGates (List (Record n)) :=
  let rows:=dedupRecords ids B (retained (fun j=>boxes[j.val])) [] 0
  let select:=markedRows (refGate ids B boxes g) rows.result [] 0
  ⟨select.result,rows.gates+select.gates⟩

theorem replay_reference {B} (ids : n≤2^v) (Bcode : CopyCode n k cap b) (D : ℕ)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool) (s : Frame n k cap b) (g : Fin k)
    (good : ∀j : Fin k,∀x∈s.boxes[j.val].rows,recordBound B x) :
    let L:=k*cap
    let C:=6*v+6*B+4
    (replayReference ids B s.boxes g).result=visible (configured D Bcode pub) s g ∧
    (replayReference ids B s.boxes g).gates≤L*(L*C+1)+L*(k*(cap*C+1)+k) := by
  intro L C
  let bank : Bank n k cap:=fun j=>s.boxes[j.val]
  let raw:=retained bank
  have valid : ∀x∈raw,recordBound B x:=by
    intro x hx;obtain ⟨j,_,yes⟩:=List.mem_flatMap.mp hx;exact good j _ yes
  have fit (js : List (Fin k)) : (js.flatMap fun j=>s.boxes[j.val].rows).length≤js.length*cap := by
    induction js with
    | nil=>simp
    | cons j js ih=>simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm cap]
                      using Nat.add_le_add (s.boxes[j.val]).rows_le ih
  have size : raw.length≤L:=by simpa [raw,bank,retained,L] using fit (List.finRange k)
  obtain ⟨unique,dedupBill⟩:=dedup_records ids raw [] 0 L valid (by simp) (by simpa using size)
  change (dedupRecords ids B raw [] 0).result=sourceRows s.boxes at unique
  have short:=protected_rows_le s.boxes
  have each (x : Record n) (hx : x∈sourceRows s.boxes) :
      (refGate ids B s.boxes g x).result=beforeHit g.val (knownTags s.boxes x) ∧
      (refGate ids B s.boxes g x).gates≤k*(cap*C+1)+k := by
    obtain ⟨j,hj⟩:=(sourceRows_iff s.boxes x).mp hx
    obtain ⟨tags,ct⟩:=archive_tags ids s.boxes x (good j _ hj) good
    obtain ⟨keep,ck⟩:=before_gate g.val (archiveTags ids B s.boxes x).1
    exact ⟨keep.trans (by rw [tags]),Nat.add_le_add ct ck.le⟩
  obtain ⟨selected,checkBill⟩:=marked_rows (refGate ids B s.boxes g) (sourceRows s.boxes) [] 0
    (k*(cap*C+1)+k) (fun x hx=>(each x hx).2)
  change (markedRows _ (dedupRecords ids B raw [] 0).result [] 0).result=_ ∧
    (dedupRecords ids B raw [] 0).gates+(markedRows _ (dedupRecords ids B raw [] 0).result [] 0).gates≤_
  rw [unique,selected];simp only [List.reverse_nil,List.nil_append]
  constructor
  · apply List.filter_congr;intro x hx;exact (each x hx).1
  · apply Nat.add_le_add
    · exact (by simpa [C] using dedupBill : (dedupRecords ids B raw [] 0).gates≤raw.length*(L*C+1)).trans (Nat.mul_le_mul_right _ size)
    · simpa only [Nat.zero_add] using checkBill.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ short) 0)

end MatchingPTAS.Resources.Serial
