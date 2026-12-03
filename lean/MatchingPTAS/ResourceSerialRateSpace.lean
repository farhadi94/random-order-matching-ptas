import MatchingPTAS.ResourceSerialVoteRate
import MatchingPTAS.ResourceFairStageGrid

/-! Read-only words and a depth-first read of the actual departure-rate
tables. Both full tables are small because their domain is bounded by
the number of trained stages. -/
namespace MatchingPTAS.Resources.Serial
variable {o w : ℕ}

def ROM.leafWords : {l : ℕ}→ROM o l→ℕ
  | _,.leaf _=>1
  | _,.fork l r=>l.leafWords+r.leafWords

theorem ROM.full_shape {l : ℕ} (x : ROM o l) : x.leafWords=2^l := by
  induction x with
  | leaf=>rfl
  | fork l r ih jh=>simp only [leafWords,ih,jh,pow_succ];omega

/-- Charge the mux tree in left-first order. Only the left child's answer
is held while executing the right child, after which two operands and the
result word suffice for the final word mux. -/
def ROM.readPeak : {l : ℕ}→ROM o l→ℕ
  | _,.leaf _=>o
  | _,.fork l r=>max l.readPeak (max (o+r.readPeak) (3*o))

theorem ROM.peak_bound {l : ℕ} (x : ROM o l) : x.readPeak≤(l+2)*o := by
  induction x with
  | leaf=>simp [readPeak];omega
  | @fork l lo hi ih jh=>
    unfold readPeak
    apply max_le
    · exact ih.trans (Nat.mul_le_mul_right _ (by omega))
    · apply max_le
      · simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add_left jh o
      · exact Nat.mul_le_mul_right _ (by omega)

def peakRateWords (S o : ℕ) :=
  let u:=wordBits (S+1)
  2*(2^((u+u)+u)*o)+((u+u)+u+2)*o+2*o+3*u

theorem departure_space (S o : ℕ) (numer den : ℕ→ℕ→ℕ→ℕ) :
    let u:=wordBits (S+1)
    let up:=rom3 (w:=u) (o:=o) numer
    let down:=rom3 (w:=u) (o:=o) den
    up.leafWords*o+down.leafWords*o+max up.readPeak down.readPeak+2*o+3*u≤peakRateWords S o ∧
    peakRateWords S o≤16*(S+1)^3*o+(3*u+2)*o+2*o+3*u := by
  intro u up down
  have count:=rate_table_size S
  have left:=up.peak_bound
  have right:=down.peak_bound
  have look:=max_le left right
  rw [up.full_shape,down.full_shape]
  constructor
  · change _≤2*(2^((u+u)+u)*o)+((u+u)+u+2)*o+2*o+3*u
    omega
  · dsimp only [peakRateWords]
    have high:=Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right o count)
    change 2*(2^((u+u)+u)*o)+((u+u)+u+2)*o+2*o+3*u≤_
    calc
      _ ≤ 2*(8*(S+1)^3*o)+((u+u)+u+2)*o+2*o+3*u := by gcongr
      _ = _ := by ring

end MatchingPTAS.Resources.Serial
