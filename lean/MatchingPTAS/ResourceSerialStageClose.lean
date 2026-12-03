import MatchingPTAS.ResourceSerialRegister
import MatchingPTAS.ResourceSerialArchive
import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourceSerialClock

/-! Closing a stage requires only two signed threshold tests and a stamp
comparison at each vertex. All thresholds can be prepared with the known
denominator before the stream. -/
namespace MatchingPTAS.Resources.Serial
variable {w n : ℕ}

def signedLT (a : Bool×Word w) (threshold : Word w) : WithGates Bool :=
  let magnitude:=below a.2 threshold
  let active:=gOr a.1 magnitude.result
  ⟨active.result,magnitude.gates+active.gates⟩

theorem signed_lt (a : Bool×Word w) (threshold : Word w) (positive : 0<val threshold) :
    (signedLT a threshold).result=decide (signValue a<(val threshold:ℤ)) ∧
    (signedLT a threshold).gates=6*w+2 := by
  obtain ⟨eq,c⟩:=below_spec a.2 threshold
  cases s:a.1 <;> simp [signedLT,gOr,s,eq,c,signValue] <;> omega

def signedLE (a : Bool×Word w) (threshold : Word w) : WithGates Bool :=
  let magnitude:=difference threshold a.2
  let active:=gOr a.1 magnitude.result.2
  ⟨active.result,magnitude.gates+active.gates⟩

theorem signed_le (a : Bool×Word w) (threshold : Word w) :
    (signedLE a threshold).result=decide (signValue a≤(val threshold:ℤ)) ∧
    (signedLE a threshold).gates=6*w+1 := by
  obtain ⟨eq,_,c⟩:=difference_spec threshold a.2
  have i : (difference threshold a.2).result.2=decide (val a.2≤val threshold):=
    Bool.eq_iff_iff.mpr (eq.trans (by simp))
  cases s:a.1 <;> simp [signedLE,gOr,s,i,c,signValue]

theorem below_one (D : Word w) (pos : 0<val D) (a : Bool×Word w) :
    (signedLT a D).result=decide (loadValue (val D) a<1) := by
  rw [(signed_lt a D pos).1]
  apply decide_eq_decide.mpr
  rw [loadValue,div_lt_one (by exact_mod_cast pos)]
  exact_mod_cast Iff.rfl

theorem below_limit (D : ℕ) (pos : 0<D) (limit : ℚ) (a : Bool×Word w) (threshold : Word w)
    (constant : (val threshold:ℤ)=⌊(D:ℚ)*limit⌋) :
    (signedLE a threshold).result=decide (loadValue D a≤limit) := by
  rw [(signed_le a threshold).1,constant]
  apply decide_eq_decide.mpr
  rw [Int.le_floor,loadValue,div_le_iff₀ (by exact_mod_cast pos),mul_comm]

def finishCell {u} (D cut : Word w) (stage next : Word u) (old : Word u) (byLoad active : Bool)
    (load count : Bool×Word w) :=
  let keep:=signedLE count cut
  let survives:=gAnd active keep.result
  let stamp:=muxWord survives.result next old
  let earlier:=equal old stage
  let light:=signedLT load D
  let heavy:=gNot light.result
  let frozen:=muxBit earlier.result heavy.result byLoad
  ((stamp.result,frozen.result),keep.gates+survives.gates+stamp.gates+earlier.gates+
    light.gates+heavy.gates+frozen.gates)

theorem finish_cell {u} (D cut : Word w) (stage next old : Word u) (byLoad active : Bool)
    (load count : Bool×Word w) (pos : 0<val D) (limit : ℚ) (constant : (val cut:ℤ)=⌊(val D:ℚ)*limit⌋) :
    let q:=finishCell D cut stage next old byLoad active load count
    q.1=(if active && decide (loadValue (val D) count≤limit) then next else old,
       if val old=val stage then decide (1≤loadValue (val D) load) else byLoad) ∧
    q.2≤12*w+7*u+12 := by
  intro q
  have co:=below_limit (val D) pos limit count cut constant
  have lo:=below_one D pos load
  obtain ⟨cmp,cmpCost⟩:=equal_spec old stage
  have ee : (equal old stage).result=decide (val old=val stage):=Bool.eq_iff_iff.mpr (cmp.trans (by simp))
  let alive:=gAnd active (signedLE count cut).result
  obtain ⟨chosen,bits⟩:=muxWord_exact alive.result next old
  have c:=(signed_le count cut).2
  have l:=(signed_lt load D pos).2
  have bo (p a b : Bool) : (muxBit p a b).result=(if p then a else b):=by cases p <;> cases a <;> cases b <;> rfl
  simp only [q,finishCell,gAnd,gNot,co,lo,ee,bo,decide_eq_true_eq]
  constructor
  · apply Prod.ext
    · simpa [alive,gAnd,co] using chosen
    · by_cases small:loadValue (val D) load<1 <;> simp [small,not_le.mpr,not_lt.mp]
  · change _≤_
    have wg : (muxWord (active && decide (loadValue (val D) count≤limit)) next old).gates=4*u:=by simpa [alive,gAnd,co] using bits
    simp [gAnd,gNot,c,l,cmpCost,wg,muxBit,gOr]
    omega

end MatchingPTAS.Resources.Serial
