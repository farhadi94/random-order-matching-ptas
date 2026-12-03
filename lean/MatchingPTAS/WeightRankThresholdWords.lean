import MatchingPTAS.CausalAllWeightsSpace
import MatchingPTAS.WeightRouterPowerSchedule
import MatchingPTAS.WeightSerialRetire

/-! Compute the public cutoff used to choose between a buffered horizon
and a sampled horizon. Its coefficient and exponent depend only on the
approximation parameter. The remaining inputs are public integer words. -/
namespace MatchingPTAS.CausalCall
open WeightBlocks Resources Resources.Serial

private theorem exact_small_sum {w : ℕ} (a b : Word w) (room : val a+val b<2^w) :
    val (plus a b false).result.1=val a+val b := by
  have z:=plus_value a b false
  simp only [bit,Bool.false_eq_true,if_false,Nat.add_zero] at z
  cases e:(plus a b false).result.2 <;> simp [e,bit] at z <;> omega

def rankCutWord {w v c : ℕ} (h vertexWidth offset : Word w) (vertices : Word v) (coeff : Word c) (power : ℕ) :=
  let doubled:=plus vertexWidth vertexWidth false
  let shifted:=plus h doubled.result.1 false
  let base:=plus shifted.result.1 offset false
  let value:=powerWord base.result.1 power
  let rank:=times value.result coeff
  let cutoff:=times rank.result (.bit false vertices)
  (⟨cutoff.result,doubled.gates+shifted.gates+base.gates+value.gates+rank.gates+cutoff.gates⟩ :
    WithGates (Word ((powerWidth w power+c)+(v+1))))

theorem rank_cut_word {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n h b K : ℕ) :
    let v:=indexBits n
    let u:=2*b+K+2
    let w:=h+2*v+u+1
    let a:=⌈(t.rankGate I).coefficient⌉₊
    let c:=a+1
    let e:=(t.rankGate I).exponent
    let p:=rankCutWord (fromNat w h) (fromNat w v) (fromNat w u) (fromNat v n) (fromNat c a) e
    val p.result=2*n*publicThreshold t I n h b K ∧
      p.gates≤15*w+5*e*w*(1+e*w)+5*c*(powerWidth w e+c)+5*(v+1)*(powerWidth w e+c+(v+1)) := by
  intro v u w a c e p
  let x:=fromNat w v
  let hv:=fromNat w h
  let off:=fromNat w u
  let twice:=plus x x false
  let shift:=plus hv twice.result.1 false
  let base:=plus shift.result.1 off false
  let value:=powerWord base.result.1 e
  let coeff:=fromNat c a
  let rank:=times value.result coeff
  let vn:=fromNat v n
  let output:=times rank.result (Word.bit false vn)
  have bound : h+2*v+u<2^w:=(show h+2*v+u<w from Nat.lt_succ_self _).trans w.lt_two_pow_self
  have xval : val x=v:=fromNat_val _ _ (by omega)
  have hval : val hv=h:=fromNat_val _ _ (by omega)
  have oval : val off=u:=fromNat_val _ _ (by omega)
  have nv : val vn=n:=fromNat_val _ _ (Nat.lt_pow_succ_log_self (by decide : 1<2) n)
  have cv : val coeff=a:=fromNat_val _ _ (a.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [c];omega)))
  have twiceEq : val twice.result.1=v+v:=by rw [show val twice.result.1=_ from exact_small_sum x x (by rw [xval];omega),xval]
  have shiftEq : val shift.result.1=h+(v+v):=by rw [show val shift.result.1=_ from exact_small_sum hv twice.result.1 (by rw [hval,twiceEq];omega),hval,twiceEq]
  have baseEq : val base.result.1=h+(v+v)+u:=by rw [show val base.result.1=_ from exact_small_sum shift.result.1 off (by rw [shiftEq,oval];omega),shiftEq,oval]
  have parameter : 1+riskLog (level b n h) n K=h+(v+v)+u:=by dsimp [u,v,indexBits,level,riskLog,logBudget];omega
  obtain ⟨power,bp⟩:=power_word base.result.1 e
  obtain ⟨valr,br⟩:=times_spec value.result coeff
  obtain ⟨valo,bo⟩:=times_spec rank.result (Word.bit false vn)
  constructor
  · change val output.result=_
    rw [show val output.result=_ from valo,show val rank.result=_ from valr,show val value.result=_ from power,
      baseEq,cv,show val (Word.bit false vn)=2*n by simp [val,bit,nv]]
    simp only [publicThreshold,parameter]
    dsimp [a,e]
    ring
  · change twice.gates+shift.gates+base.gates+value.gates+rank.gates+output.gates≤_
    have u1 : twice.gates=5*w:=plus_gates ..
    have u2 : shift.gates=5*w:=plus_gates ..
    have u3 : base.gates=5*w:=plus_gates ..
    change value.gates≤_ at bp
    change rank.gates≤_ at br
    change output.gates≤_ at bo
    omega

end MatchingPTAS.CausalCall
