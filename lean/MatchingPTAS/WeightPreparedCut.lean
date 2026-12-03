import MatchingPTAS.WeightRankThresholdWords

/-! The one public binary cutoff for all the prefix guesses of a weight
block. Its width is linear in the confidence and vertex-ID lengths and
its arithmetic circuit has quadratic size in the same parameter. -/
namespace MatchingPTAS.CausalCall
open WeightBlocks Resources Resources.Serial

noncomputable def cutWidth {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n h b K : ℕ) :=
  let u:=2*b+K+2
  let v:=indexBits n
  let w:=h+2*v+u+1
  powerWidth w (t.rankGate I).exponent+(⌈(t.rankGate I).coefficient⌉₊+1)+(v+1)

noncomputable def preparedCut {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n h b K : ℕ) :
    WithGates (Word (cutWidth t I n h b K)) :=
  let u:=2*b+K+2
  let v:=indexBits n
  let w:=h+2*v+u+1
  let c:=⌈(t.rankGate I).coefficient⌉₊
  rankCutWord (fromNat w h) (fromNat w v) (fromNat w u) (fromNat v n) (fromNat (c+1) c) (t.rankGate I).exponent

theorem prepared_cut_bounds {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I b K : ℕ) :
    ∃C : ℕ,∀n h : ℕ,let Λ:=logBudget n h
      val (preparedCut t I n (h+1) b K).result=2*n*publicThreshold t I n (h+1) b K ∧
      cutWidth t I n (h+1) b K≤C*Λ ∧ (preparedCut t I n (h+1) b K).gates≤C*Λ^2 := by
  let u:=2*b+K+2
  let c:=⌈(t.rankGate I).coefficient⌉₊+1
  let e:=(t.rankGate I).exponent
  let A:=u+5
  let D:=1+e*A+c+2
  let C:=15*A+5*e*A*(1+e*A)+5*c*D+10*D+D
  refine ⟨C,?_⟩
  intro n h Λ
  let v:=indexBits n
  let w:=h+1+2*v+u+1
  obtain ⟨value,work⟩:=rank_cut_word t I n (h+1) b K
  have pos : 0<Λ:=Nat.succ_pos _
  have vh : v≤Λ:=by dsimp [v,Λ,indexBits,logBudget];omega
  have hh : h+1≤Λ:=by dsimp [Λ,logBudget];omega
  have grow (a : ℕ) : a≤a*Λ:=by simpa using Nat.mul_le_mul_left a pos
  have wc : w≤A*Λ:=by dsimp [w,A];nlinarith only [vh,hh,grow u,pos]
  have pw : powerWidth w e≤(1+e*A)*Λ:=by rw [power_width];nlinarith only [Nat.mul_le_mul_left e wc,pos]
  have vv : v+1≤2*Λ:=by omega
  have width : powerWidth w e+c+(v+1)≤D*Λ:=by dsimp [D];nlinarith only [pw,grow c,vv]
  have cap : powerWidth w e+c≤D*Λ:=by omega
  have first : 1+e*w≤(1+e*A)*Λ:=by nlinarith only [pos,Nat.mul_le_mul_left e wc]
  have exactWork : (preparedCut t I n (h+1) b K).gates≤
      15*w+5*e*w*(1+e*w)+5*c*(powerWidth w e+c)+5*(v+1)*(powerWidth w e+c+(v+1)):=work
  refine ⟨value,width.trans (Nat.mul_le_mul_right Λ (by dsimp [C];omega)),exactWork.trans ?_⟩
  apply le_trans _ (show
      15*(A*Λ)+5*e*(A*Λ)*((1+e*A)*Λ)+5*(c*Λ)*(D*Λ)+5*(2*Λ)*(D*Λ)≤C*Λ^2 by
    dsimp only [C]
    have L2 : Λ≤Λ^2:=by nlinarith only [Nat.mul_le_mul_left Λ pos]
    nlinarith only [Nat.mul_le_mul_left (15*A) L2])
  gcongr <;> first | exact wc | exact first | exact grow c | exact cap | exact vv | exact width

end MatchingPTAS.CausalCall
