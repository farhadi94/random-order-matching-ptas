import MatchingPTAS.ResourceSerialPublicStage
import MatchingPTAS.ResourceRelativeRates
import MatchingPTAS.ResourceSerialClock

namespace MatchingPTAS.Resources.Serial

/-- A public quota after the reference subwindow uses the decremented
denominator. If that denominator vanishes the rational request is zero.
This covers all inverse stage rates, including the degenerate value one. -/
def quotaRateWord {w} (t:Word w) (middle:Bool) :=
  let one:=fromNat w 1
  let dec:=difference t one
  let bot:=if middle then dec.result.1 else t
  let nz:=difference bot one
  WithGates.mk (if nz.result.2 then (one,bot) else (zero w,one)) (dec.gates+nz.gates)

theorem quota_rate_word {w} (t:Word w) (middle:Bool) (pos:0<val t) :
    let relative:ℚ:=if middle then 1/((val t:ℚ)-1) else 1/(val t:ℚ)
    let rate:=clippedChance relative
    let run:=quotaRateWord t middle
    val run.result.1=rate.num.toNat ∧ val run.result.2=rate.den ∧ run.gates=12*w:=by
  intro relative rate run
  let one:=fromNat w 1
  have vo:val one=1:=fromNat_val w 1 (lt_of_le_of_lt (show 1≤val t from pos) (val_lt t))
  let d:=difference t one
  have dec:val d.result.1=val t-1:=by
    have comparison := (difference_spec t one).1.mpr (by omega : val one≤val t)
    simpa only [d,vo] using (difference_spec t one).2.1 comparison
  let bot:=if middle then d.result.1 else t
  let nz:=difference bot one
  have formula:relative=1/(val bot:ℚ):=by
    cases middle <;> simp only [relative,bot,Bool.false_eq_true,ite_false,ite_true,dec]
    rw [Nat.cast_sub pos,Nat.cast_one]
  have paid:run.gates=12*w:=by
    change d.gates+nz.gates=12*w
    rw [show d.gates=6*w from (difference_spec ..).2.2,show nz.gates=6*w from (difference_spec ..).2.2];omega
  by_cases valid:0<val bot
  · have yes:nz.result.2=true:=(difference_spec bot one).1.mpr (vo ▸ valid)
    have lim:(1:ℚ)≤val bot:=by exact_mod_cast valid
    have value:rate=(val bot:ℚ)⁻¹:=by
      rw [show rate=clippedChance (1/(val bot:ℚ)) from congrArg clippedChance formula]
      unfold clippedChance
      rw [max_eq_right (by positivity),min_eq_right (by exact (div_le_one (by positivity)).mpr lim),one_div]
    change val (if nz.result.2 then (one,bot) else (zero w,one)).1=_ ∧
      val (if nz.result.2 then (one,bot) else (zero w,one)).2=_ ∧ _
    simp only [yes,ite_true,value,Rat.inv_natCast_num_of_pos valid,Rat.inv_natCast_den_of_pos valid,vo,Int.toNat_one]
    exact ⟨trivial,trivial,paid⟩
  · have no:nz.result.2=false:=Bool.eq_false_iff.mpr (fun y=>valid (by have a:val one≤val bot:=(difference_spec bot one).1.mp y;omega))
    have value:rate=0:=by simp [rate,formula,show val bot=0 by omega,clippedChance]
    change val (if nz.result.2 then (one,bot) else (zero w,one)).1=_ ∧
      val (if nz.result.2 then (one,bot) else (zero w,one)).2=_ ∧ _
    simpa [no,value,val_zero,vo] using paid

end MatchingPTAS.Resources.Serial
