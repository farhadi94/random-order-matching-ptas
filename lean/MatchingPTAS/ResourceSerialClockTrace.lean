import MatchingPTAS.ResourceSerialClock
import MatchingPTAS.ResourceFairPrefixBits
import MatchingPTAS.ResourceClockSpace
/-! Accumulate the bit cost of the physical clock on any actual prefix.
The remaining tail of the calendar pays for exactly the boundary crossings,
even when arbitrarily many consecutive windows receive zero records. -/
namespace MatchingPTAS.Resources.Serial
variable {J X : Type}

def registerTrace (w : ℕ) : ClockPC J→List X→WithGates (List (Op J X))
  | _,[]=>⟨[],0⟩
  | pc,x::xs=>
    let next:=oneClock w pc
    let rem:=registerTrace w next.result.2 xs
    ⟨.arrival (pc.current.map Prod.fst) x::entryOps next.result.1++rem.result,next.gates+rem.gates⟩

theorem register_trace (w : ℕ) (pos : 0<w) (pc : ClockPC J) (xs : List X)
    (fit : ValidPC (fun y=>y.2<2^w) pc) :
    (registerTrace w pc xs).result=oneTrace pc xs ∧
    (registerTrace w pc xs).gates≤(xs.length+pc.tail.length)*(6*w) := by
  induction xs generalizing pc with
  | nil=>simp [registerTrace,oneTrace]
  | cons x xs ih=>
    obtain ⟨eq,paid⟩:=one_clock w pos pc fit.2 fit.1
    have valid:=valid_afterOne (fun y : J×ℕ=>y.2<2^w) (fun _ _ _ h t=>h.trans_lt t) pc fit
    obtain ⟨rest,cost⟩:=ih _ valid
    have preserve:=afterOne_budget pc
    simp only [registerTrace,oneTrace,eq,rest,List.length_cons,true_and]
    apply (Nat.add_le_add paid cost).trans_eq
    rw [←Nat.add_mul]
    congr 1;omega

def clockReplay (w : ℕ) (plan : List (J×ℕ)) (xs : List X) :=
  let init:=normalizeClock w plan
  let pass:=registerTrace w init.result.2 xs
  WithGates.mk (entryOps init.result.1++pass.result) (init.gates+pass.gates)

theorem prefix_clock_charge (w : ℕ) (pos : 0<w) (plan : List (J×ℕ)) (xs : List X)
    (fit : ∀y∈plan,y.2<2^w) :
    (clockReplay w plan xs).result=prefixOps plan xs ∧
    (clockReplay w plan xs).gates≤(xs.length+plan.length)*(6*w) := by
  obtain ⟨eq,bill⟩:=normalize_clock w pos plan fit
  have valid:=valid_advance (fun y : J×ℕ=>y.2<2^w) (fun _ _ _ h t=>h.trans_lt t) plan fit
  obtain ⟨tail,late⟩:=register_trace w pos (advance plan).2 xs valid
  have conserve:=advance_budget plan
  simp only [clockReplay,prefixOps,eq,bill,tail,true_and]
  apply (Nat.add_le_add_left late _).trans_eq
  rw [←Nat.add_mul];congr 1;omega

end MatchingPTAS.Resources.Serial
