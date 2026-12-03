import MatchingPTAS.ResourceSerialFrameLayout
import MatchingPTAS.ResourceFairPaidPath

/-! Space for the materialized stages of one actual original-label replay.
The six buffers can retain the originals in any order; each live row is
bounded by the same input precision as the bank. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
variable {n v B k cap b t : ℕ}

private theorem retained_cap (bank : Bank n k cap) : (retained bank).length≤k*cap:=by
  have len (js : List (Fin k)) : (js.flatMap (fun j=>(bank j).rows)).length≤js.length*cap:=by
    induction js with
    | nil=>simp
    | cons j js ih=>simpa only [List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul,Nat.add_comm cap]
                    using Nat.add_le_add (bank j).rows_le ih
  simpa [retained] using len (List.finRange k)

private theorem dedup_memory (ids : n≤2^v) (xs seen : List (Record n)) (fee L : ℕ)
    (valid : ∀x∈xs,recordBound B x) (prior : ∀x∈seen,recordBound B x) (fit : xs.length+seen.length≤L) :
    let out:=(dedupRecords ids B xs seen fee).result
    (∀x∈out,recordBound B x) ∧ out.length≤L := by
  induction xs generalizing seen fee with
  | nil=>simpa [dedupRecords] using And.intro prior fit
  | cons x xs ih=>
    have usable:=valid x List.mem_cons_self
    have tail : ∀y∈xs,recordBound B y:=fun y hy=>valid y (List.mem_cons_of_mem _ hy)
    dsimp only [dedupRecords]
    split
    · exact ih _ _ tail prior (by simp only [List.length_cons] at fit;omega)
    · exact ih _ _ tail (by intro y hy;rcases List.mem_cons.mp hy with rfl|a;exact usable;exact prior y a)
        (by simp_all [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])

private theorem select_memory (f : Record n→WithGates Bool) (xs seen : List (Record n)) (c L : ℕ)
    (valid : ∀x∈xs,recordBound B x) (prior : ∀x∈seen,recordBound B x) (fit : xs.length+seen.length≤L) :
    let out:=(markedRows f xs seen c).result
    (∀x∈out,recordBound B x) ∧ out.length≤L := by
  induction xs generalizing seen c with
  | nil=>simpa [markedRows] using And.intro prior fit
  | cons x xs ih=>
    have usable:=valid x List.mem_cons_self
    have tail : ∀y∈xs,recordBound B y:=fun y hy=>valid y (List.mem_cons_of_mem _ hy)
    dsimp only [markedRows];split
    · exact ih _ _ tail (by intro y hy;rcases List.mem_cons.mp hy with rfl|a;exact usable;exact prior y a)
        (by simp_all [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])
    · exact ih _ _ tail prior (by simp only [List.length_cons] at fit;omega)

private theorem coin_memory (p : ℚ) (xs : List (Record n)) (tape : WordTape t) (i : ℕ)
    (rows : ∀x∈xs,recordBound B x) : ∀x∈fairPath (replayTree p xs) tape i,recordBound B x:=by
  have all (s : List (Record n)) (hs:∀x∈s,recordBound B x) :
      ∀x∈fairPath (stepTree (fun _ _=>p) (fun a tail yes=>if yes then a::tail else tail) xs s) tape i,recordBound B x:=by
    induction xs generalizing s i with
    | nil=>exact hs
    | cons x xs ih=>
      dsimp only [stepTree,ratNode,fairPath]
      apply ih _ (fun y hy=>rows y (List.mem_cons_of_mem _ hy))
      split
      · intro q h;rcases List.mem_cons.mp h with rfl|now;exact rows _ List.mem_cons_self;exact hs q now
      · exact hs
  exact all [] (by simp)

def replayBuffers (ids : n≤2^v) (B : ℕ) (boxes : Vector (Box (Record n) cap) k) (g : Fin k)
    (row : Option (Vertices n)) (p : ℚ) (bits : WordTape t) (i : ℕ) : Fin 6→List (Record n) :=
  let raw:=retained (fun j=>boxes[j.val])
  let unique:=(dedupRecords ids B raw [] 0).result
  let seen:=(replayReference ids B boxes g).result
  let eligible:=(entryReplay ids B boxes g row).result
  let hits:=fairPath (replayTree p eligible) bits i
  ![raw,unique,seen,eligible,hits,hits.reverse]

theorem replay_buffers (ids : n≤2^v) (boxes : Vector (Box (Record n) cap) k) (g : Fin k)
    (row : Option (Vertices n)) (p : ℚ) (bits : WordTape t) (i : ℕ)
    (source : ∀j : Fin k,∀x∈boxes[j.val].rows,recordBound B x) :
    ∃saved : Fin 6→{xs : List (SmallRecord n B) // xs.length≤k*cap},
      ∀j,(saved j).val.map Subtype.val=replayBuffers ids B boxes g row p bits i j := by
  let raw:=retained (fun j=>boxes[j.val])
  have clean : ∀x∈raw,recordBound B x:=by intro x hx;obtain ⟨j,_,mem⟩:=List.mem_flatMap.mp hx;exact source _ _ mem
  have size : raw.length≤k*cap:=retained_cap _
  have uni:=dedup_memory ids raw [] 0 (k*cap) clean (by simp) (by simpa using size)
  have check:=select_memory (refGate ids B boxes g) _ [] 0 (k*cap) uni.1 (by simp) (by simpa using uni.2)
  have sc : (replayReference ids B boxes g).result.length≤k*cap:=check.2
  have eligible : (∀x∈(entryReplay ids B boxes g row).result,recordBound B x) ∧ (entryReplay ids B boxes g row).result.length≤k*cap:=by
    cases row with
    | none=>exact check
    | some s=>exact select_memory (survivesGate ids s) _ [] 0 _ check.1 (by simp) (by simpa using sc)
  have coin:=coin_memory p _ bits i eligible.1
  have count:=(replay_path_length p _ bits i).trans eligible.2
  let lists:=replayBuffers ids B boxes g row p bits i
  have valid (j : Fin 6) : (∀x∈lists j,recordBound B x) ∧ (lists j).length≤k*cap:=by
    fin_cases j
    · exact ⟨clean,size⟩
    · exact uni
    · exact check
    · exact eligible
    · exact ⟨coin,count⟩
    · simpa [lists,replayBuffers] using And.intro coin count
  refine ⟨fun j=>⟨(lists j).attachWith _ (valid j).1,(List.length_attachWith (H:=(valid j).1)).le.trans (valid j).2⟩,?_⟩
  exact fun j=>List.attachWith_map_subtype_val _

end MatchingPTAS.Resources.Serial
