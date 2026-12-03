import MatchingPTAS.ResourceSerialArrival
import MatchingPTAS.ResourceSerialBoundary
import MatchingPTAS.ResourceFairStageGrid

/-! Discharge run-dependent operand sizes from the controller's exact
common-denominator invariant, including scratch between physical records. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {n v cap w t k b : ℕ}

theorem magnitude_on_grid {D A} (z : Bool×Word w) (pd : 0<D) (grid : OnGrid D A (loadValue D z)) :
    val z.2≤A := by
  obtain ⟨j,same,fit⟩:=grid
  have eq : signValue z=j:=by
    apply Int.cast_injective (α:=ℚ)
    exact (div_left_inj' (Nat.cast_ne_zero.mpr pd.ne')).mp same
  have mag : (signValue z).natAbs=val z.2:=by cases s:z.1 <;> simp [signValue,s]
  rwa [←mag,eq]

theorem write_operands {A U S} (one : Word w) (pos : 0<val one) (da : val one≤A) (room : U+A<2^w)
    (s : StoredSlot n cap w) (grid : GridSlot (val one) A U S (s.denote (val one))) (e : Edge n)
    (stages : S<2^v) : storedOk one e s ∧ stampOk s v := by
  have atCell (xs : Vector (Bool×Word w) n) (d : ℕ)
      (g : GridArray (val one) d (xs.map (loadValue (val one)))) (i : Fin n) : val xs[i.val].2≤d :=
    magnitude_on_grid _ pos (by simpa only [Vector.getElem_map] using g i)
  cases s with
  | reference prior rows | frozen prior=>exact ⟨trivial,fun j=>(grid.2 j).trans_lt stages⟩
  | stopped=>exact ⟨trivial,trivial⟩
  | candidates prior T score load=> exact ⟨⟨(Nat.add_le_add (atCell _ _ grid.2.2 e.lo) (atCell _ _ grid.2.1 e.hi)).trans_lt room,
      (Nat.add_le_add (atCell _ _ grid.2.2 e.hi) (atCell _ _ grid.2.1 e.lo)).trans_lt room⟩,
      fun j=>(grid.1.2 j).trans_lt stages⟩
  | degrees prior T load count=>exact ⟨⟨(Nat.add_le_add (atCell _ _ grid.2.2 e.lo) da).trans_lt room,
      (Nat.add_le_add (atCell _ _ grid.2.2 e.hi) da).trans_lt room⟩,fun j=>(grid.1.2 j).trans_lt stages⟩

theorem arrived_on_grid {O I W : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B C S o q : ℕ)
    (capFit : cap<2^q) (one : Word w) (pos : 0<val one) (unit : Record n→ℕ)
    (win : Option (Window a.K)) (s : StoredFrame n a.K cap a.B w) (x : Record n)
    (words : WordTape t) (off : ℕ) (fit : recordBound B x) (A U : ℕ) (da : val one≤A) (space : U+A<2^w)
    (grid : GridFrame (val one) A U S (s.denote (val one))) (rates : Bounds (a.code (cap:=cap) unit) o)
    (thresholds : ∀j,(a.toll j).num.natAbs<2^C ∧ (a.toll j).den<2^C) :
    let code:=a.code (cap:=cap) unit
    let state:=s.denote (val one)
    let u:=wordBits (S+1)
    let job:=serialArrival a ids B C u (o+1) q capFit one unit win s x words off
    job.result.denote (val one)=applyPhysical code win state (fairPath (voteTree code state x) words off) x ∧
      job.gates≤voteWork n a.K v B C u (o+1)+commitCost n a.K v B C w q := by
  intro code state u job
  have fitS : S<2^u:=Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (wordBounds (S+1) (by omega)).1
  have safe (j : Fin a.K) :=write_operands one pos da space s.slots[j.val]
    (by simpa only [StoredFrame.denote,Vector.getElem_map] using (grid j).1) x.edge fitS
  exact serial_arrival a ids B C u (o+1) q capFit one pos unit win s x words off fit (fun j=>(safe j).1) thresholds
    (fun j p eq=>legal_rate_operands code state grid o rates j p eq x.edge)

end MatchingPTAS.Resources.Serial
