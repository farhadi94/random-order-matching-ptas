import MatchingPTAS.ResourceSerialFrameWrite

/-! Replay and installation work on a bounded retained list. The replay coin
answers are taken from the actual fair-word tape of the entry operation. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap v k b w t : ℕ} {τ : ℚ}

theorem fair_path_map {A U V} (x : CoinPlan A U) (f : A→V) (words : WordTape t) (off : ℕ) :
    fairPath (x.mapPlan f) words off=f (fairPath x words off) := by
  induction x generalizing off with
  | done=>rfl
  | request a d ha hd nx ih=>simp only [CoinPlan.mapPlan,fairPath,ih]

def installReplay (q : ℕ) (capFits : cap<2^q) (rows : List (Record n)) (fit : rows.length<2^q)
    (s : StoredSlot n cap w) : WithGates (StoredSlot n cap w) :=
  match s with
  | .frozen p=>
    let cmp:=difference (fromNat q cap) (fromNat q rows.length)
    if yes : cmp.result.2 then
      have room : rows.length≤cap:=by
        have ok:=(difference_spec (fromNat q cap) (fromNat q rows.length)).1
        rw [fromNat_val _ _ fit,fromNat_val _ _ capFits] at ok
        exact ok.mp yes
      ⟨.reference p (.live rows room),cmp.gates⟩
    else ⟨.stopped,cmp.gates⟩
  | _=>⟨.stopped,0⟩

theorem install_replay (D q : ℕ) (capFits : cap<2^q) (rows : List (Record n)) (fit : rows.length<2^q)
    (s : StoredSlot n cap w) :
    (installReplay q capFits rows fit s).result.denote D=replaySlot (s.denote D) rows ∧
    (installReplay q capFits rows fit s).gates≤6*q := by
  cases s with
  | frozen p=>
    obtain ⟨eq,_,c⟩:=difference_spec (fromNat q cap) (fromNat q rows.length)
    rw [fromNat_val _ _ fit,fromNat_val _ _ capFits] at eq
    by_cases small:rows.length≤cap <;> simp [installReplay,replaySlot,StoredSlot.denote,eq,small,c]
  | reference | candidates | degrees | stopped=>simp [installReplay,replaySlot,StoredSlot.denote]

def emptySnap (n w : ℕ) : StoredSnap n w :=
  ⟨Vector.replicate n (false,zero w),Vector.replicate n 0,Vector.replicate n false⟩

theorem empty_snap (D : ℕ) :
    (emptySnap n w).denote D=⟨Vector.replicate n 0,Vector.replicate n 0,Vector.replicate n false⟩:=by
  simp [emptySnap,StoredSnap.denote,loadValue,signValue]

def installPolicy (stage : ℕ) : StoredSlot n cap w→Option (Departure n)
  | .frozen p=>some ⟨stage,p.stamp⟩
  | _=>none

theorem install_policy (D stage : ℕ) (s : StoredSlot n cap w) :
    installPolicy stage s=frozenStatus (s.denote D) stage :=by cases s <;> rfl

def replayBill (n k cap v B : ℕ) :=
  let L:=k*cap
  let C:=6*v+6*B+4
  L*(L*C+1)+L*(k*(cap*C+1)+k)+L*(2*(n*(3*v))+2)

theorem recipe_replay (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B D : ℕ) (unit : Record n→ℕ)
    (s : StoredFrame n a.K cap a.B w) (g : Fin a.K) (f : Option (Vertices n))
    (good : ∀j : Fin a.K,∀x∈s.boxes[j.val].rows,recordBound B x) :
    let run:=entryReplay ids B s.boxes g f
    let visibleRows:=visible (a.code unit) (s.denote D) g
    run.result=(match f with | none=>visibleRows | some row=>visibleRows.filter (surviving row.rows.toFinset)) ∧
    run.result.length≤a.K*cap ∧ run.gates≤replayBill n a.K cap v B := by
  have src:=entry_replay ids (a.baseCode unit) (priceSlots W τ) a.edgeTest (s.denote D) g f good
  cases f <;> exact src

/-- The length bound is independent of how many numerical bits the stored
labels use, so the executable replay needs no promised label-width proof. -/
theorem replay_capacity (ids : n≤2^v) (B : ℕ) (boxes : Vector (Box (Record n) cap) k) (g : Fin k)
    (censor : Option (Vertices n)) : (entryReplay ids B boxes g censor).result.length≤k*cap := by
  have ded (xs a : List (Record n)) (c : ℕ) :
      (dedupRecords ids B xs a c).result.length≤xs.length+a.length:=by
    induction xs generalizing a c with
    | nil=>simp [dedupRecords]
    | cons x xs ih=>
      unfold dedupRecords
      apply (ih _ _).trans
      split <;> simp <;> omega
  have filtered {T : Type} (pred : T→WithGates Bool) (xs a : List T) (c : ℕ) :
      (markedRows pred xs a c).result.length≤xs.length+a.length:=by
    induction xs generalizing a c with
    | nil=>simp [markedRows]
    | cons x xs ih=>
      unfold markedRows
      apply (ih _ _).trans
      split <;> simp <;> omega
  have counts (js : List (Fin k)) : (js.flatMap fun j=>boxes[j.val].rows).length≤js.length*cap:=by
    induction js with
    | nil=>simp
    | cons j js ih=>simpa only [List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul,Nat.add_comm cap]
                     using Nat.add_le_add boxes[j.val].rows_le ih
  let incoming:=retained (fun j : Fin k=>boxes[j.val])
  have raw : incoming.length≤k*cap:=by simpa [incoming,retained] using counts (List.finRange k)
  have first:=(ded incoming [] 0).trans (by simpa using raw)
  have second : (replayReference ids B boxes g).result.length≤k*cap:=
    (filtered _ _ [] 0).trans (by simpa using first)
  cases censor with
  | none=>exact second
  | some row=>exact (filtered _ _ [] 0).trans (by simpa using second)

end MatchingPTAS.Resources.Serial
