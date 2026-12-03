import MatchingPTAS.WeightHorizonBankSize
import MatchingPTAS.WeightHorizonController
import MatchingPTAS.WeightSerialRetire
import Mathlib.Algebra.Order.Ring.Pow

/-! Integer-only initialization of the horizon controller for the ratio
actually used by the unknown-weight algorithm. Bernoulli's inequality
gives an explicit doubling index for its public counting loop. -/
namespace MatchingPTAS.UnknownLength
open Resources Resources.Serial WeightBlocks LengthGrid

theorem doubles_after_denominator {d : ℕ} (pd : 0<d) :
    2≤(1+1/(d:ℚ))^d := by
  have hn : 0<(d:ℚ) := by exact_mod_cast pd
  have h := one_add_mul_le_pow (show (-2:ℚ)≤1/(d:ℚ) by linarith [one_div_pos.mpr hn]) d
  rw [mul_one_div_cancel hn.ne'] at h
  norm_num at h ⊢
  exact h

theorem initialize_length_grid (b n : ℕ) (hb : 1<b) (hn : 0<n) :
    let d:=b*b^b
    let f:=1+(1/(b:ℝ))/((b^b:ℕ):ℝ)
    let top:=n*n
    let l:=indexBits top
    let j:=d*l
    let v:=j+2
    let k:=d+2
    let a:=fromNat k (d+1)
    let z:=fromNat k d
    let m:=fromNat l top
    let size:=countBankRows a z m v j
    let w:=val size.result+1
    let row:=fun i : Fin (val size.result)=>computeHorizon w z i.val
    val size.result=bankSize n f ∧ size.gates≤j*(gridPowerCost k l j+5*v)+5*v ∧
      (∀i,val (row i).result=lengthAt f i.val) ∧
      (∑i,(row i).gates)≤(val size.result)^2*(6*w+w*(6*(k+1))+5*w) := by
  intro d f top l j v k a z m size w row
  have pd : 0<d:=Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have rf : (0:ℚ)<d := by exact_mod_cast pd
  have one : 1≤top := Nat.mul_pos hn hn
  have mval : val m=top := fromNat_val _ _ (Nat.lt_pow_succ_log_self (b:=2) (by decide) _)
  have zval : val z=d := fromNat_val _ _ (d.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [k];omega)))
  have aval : val a=d+1 := fromNat_val _ _ ((d+1).lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [k];omega)))
  let q : ℚ:=1+1/d
  have repr : (val a:ℚ)/val z=q:=by rw [aval,zval];dsimp [q];push_cast;field_simp
  have ratio : 1<q:=lt_add_of_pos_right _ (one_div_pos.mpr rf)
  have fac : (q:ℝ)=f:=by dsimp [q,d,f];push_cast;ring
  have test := count_bank_rows n d v a z m (by omega) (one.trans_lt (by rw [←mval];exact val_lt _))
    (mval.trans (max_eq_right one).symm) q repr ratio (doubles_after_denominator pd) (by
      rw [max_eq_right one]
      change j+1<2^(j+2)
      exact (j+1).lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [max_eq_right one,fac] at test
  obtain ⟨exactSize,charge⟩:=test
  have rows:=total_horizon_table z (by omega) (val size.result)
  have hf : 1+1/(val z:ℝ)=f:=by rw [zval];dsimp [f,d];push_cast;ring
  exact ⟨exactSize,charge,fun i=> (rows.1 i).trans (congrArg (fun r=>lengthAt r i.val) hf),rows.2⟩

end MatchingPTAS.UnknownLength
