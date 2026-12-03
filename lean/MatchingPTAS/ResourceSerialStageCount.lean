import MatchingPTAS.ResourceSerialCeiling
import MatchingPTAS.ResourceSerialLoopRegister
import MatchingPTAS.ResourceSerialClock
import MatchingPTAS.AcquisitionGeometry

namespace MatchingPTAS.Resources.Serial

def logIndex {w} (x : Word w) : ℕ→ℕ→WithGates (Word w)
  | 0,paid=>⟨fromNat w 0,paid⟩
  | i+1,paid=>let ge:=powerLE x i
               if ge.result then ⟨fromNat w i,paid+ge.gates⟩ else logIndex x i (paid+ge.gates)

theorem log_index {w} (x : Word w) (pos:0<val x) :
    val (logIndex x w 0).result=Nat.log 2 (val x) ∧ (logIndex x w 0).gates≤w*(6*w) := by
  let a:=Nat.log 2 (val x)
  have a_lim:a<w:=by
    have order : 2^a<2^w:=(Nat.pow_log_le_self _ (by omega)).trans_lt (val_lt x)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp order
  have enough:a<2^w:=a_lim.trans_le (Nat.lt_two_pow_self).le
  have ok j:(powerLE x j).result=true ↔ j≤a:=by
    rw [(power_le x j).1,decide_eq_true_eq]
    exact (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega)).symm
  have iter (j fee : ℕ) (J:a<j) :
      val (logIndex x j fee).result=a ∧ (logIndex x j fee).gates≤fee+j*(6*w):=by
    induction j generalizing fee with
    | zero=>omega
    | succ j ih=>
      have g:=(power_le x j).2
      by_cases h:j≤a
      · have same:j=a:=by omega
        have yes: (powerLE x j).result=true:=(ok j).mpr h
        rw [logIndex,if_pos yes]
        refine ⟨by rw [same,fromNat_val _ _ enough],?_⟩
        change fee+(powerLE x j).gates≤fee+(j+1)*(6*w)
        rw [Nat.succ_mul j];omega
      · have no:(powerLE x j).result=false:=Bool.eq_false_iff.mpr (fun e=>h ((ok j).mp e))
        obtain ⟨o,c⟩:=ih _ (by omega)
        simp only [logIndex,no,Bool.false_eq_true,↓reduceIte]
        refine ⟨o,c.trans ?_⟩;rw [Nat.succ_mul j];omega
  simpa only [Nat.zero_add] using iter w 0 a_lim

def halfLow {w} : Word (w+1) → Word w
  | .bit _ rest=>rest

theorem double_ceil_tail {w} (x d : Word w) (p:0<val d) :
    val (halfLow (doubleCeil x d).result)=⌈(val x:ℚ)/(val d:ℚ)⌉₊ := by
  obtain ⟨eq,_⟩:=double_ceiling x d p
  have two : val (doubleCeil x d).result=2*val (halfLow (doubleCeil x d).result):=by
    simp [doubleCeil,halfLow,val,bit]
  omega

def stageCount {w} (n p d k : Word w) :=
  let m:=shortProduct n p
  let c:=doubleCeil m.result d
  let log:=logIndex (halfLow c.result) (w+1) 0
  let add:=plus log.result (zero (w+1)) true
  let out:=shortProduct (widen k) add.result.1
  WithGates.mk out.result (m.gates+c.gates+log.gates+add.gates+out.gates)

theorem stage_count {w} (g : Acquisition.Design) (n p d k : Word w) (pn:0<val n) (pd:0<val d)
    (ratio:(val p:ℚ)/(val d:ℚ)=max 1 (2*g.A/(g.ratio-1))) (count:val k=g.k)
    (product:val n*val p<2^w) (fits:g.stages (val n)<2^(w+1)) :
    let run:=stageCount n p d k
    val run.result=g.stages (val n) ∧
    run.gates≤w*(10*(w+w))+(w*(6*(w+1))+6*w+9*(w+1))+(w+1)*(6*(w+1))+5*(w+1)+(w+1)*(10*((w+1)+(w+1))) := by
  intro run
  let m:=shortProduct n p
  obtain ⟨mv,mc⟩:=short_product n p product
  change val m.result=_ at mv
  let c:=doubleCeil m.result d
  obtain ⟨_,cc⟩:=double_ceiling m.result d pd
  have top:val (halfLow c.result)=g.top (val n):=by
    rw [show val (halfLow c.result)=_ from double_ceil_tail m.result d pd,mv]
    have rational : ((val n*val p:ℕ):ℚ)/(val d:ℚ)=(val n:ℚ)*(max 1 (2*g.A/(g.ratio-1))):=by
      rw [←ratio,Nat.cast_mul];ring
    rw [rational];unfold Acquisition.Design.top Acquisition.initialTop
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℚ)≤val n),mul_one]
    have fixed: (val n:ℚ)*(2*g.A/(g.ratio-1))=2*g.A*(val n:ℚ)/(g.ratio-1):=by ring
    rw [fixed,(Nat.ceil_mono (R:=ℚ)).map_max,Nat.ceil_natCast]
  have pos:0<val (halfLow c.result):=top ▸ pn.trans_le (Acquisition.initialTop_bounds ..).1
  let l:=logIndex (halfLow c.result) (w+1) 0
  obtain ⟨lv,lc⟩:=log_index (halfLow c.result) pos
  change val l.result=_ at lv;rw [top] at lv
  have logFit : val l.result+1<2^(w+1):=by
    have low:Nat.log 2 (g.top (val n))<w+1:=by
      have ok:2^(Nat.log 2 (g.top (val n)))<2^(w+1):=(Nat.pow_log_le_self _ (by omega)).trans_lt (top ▸ val_lt (halfLow c.result))
      exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ok
    exact (by omega : val l.result+1≤w+1).trans_lt Nat.lt_two_pow_self
  have added:=quota_tally (w+1) (val l.result) true (by simpa [bit] using logFit)
  rw [show fromNat (w+1) (val l.result)=l.result from word_value_injective _ (fromNat_val _ _ (val_lt _))] at added
  let k':=plus l.result (zero (w+1)) true
  have kv:val k'.result.1=val l.result+1:=added.1
  have value:val (widen k)*val k'.result.1=g.stages (val n):=by
    rw [widen_val,count,kv,lv];simp [Acquisition.Design.stages,Nat.add_comm]
  obtain ⟨reservation,last⟩:=short_product (widen k) k'.result.1 (value.trans_lt fits)
  exact ⟨reservation.trans value,(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mc cc) lc) (plus_gates ..).le) last)⟩

end MatchingPTAS.Resources.Serial
