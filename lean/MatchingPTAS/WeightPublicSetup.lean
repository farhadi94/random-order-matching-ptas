import MatchingPTAS.WeightRankThresholdWords
import MatchingPTAS.ResourceSerialCommonGrid
import MatchingPTAS.ResourceSerialLoopRegister

/-! Compute the edge-count ceiling and the full-buffer capacity from the
public vertex count and confidence precision. The factor depending on the
weight base is a fixed literal. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial

def publicWords {v w c : ℕ} (vertices : Word v) (height idLength offset : Word w) (factor : Word c) :=
  let square:=times vertices vertices
  let size:=plus height idLength false
  let depth:=plus size.result.1 offset false
  let weighted:=times depth.result.1 factor
  let limit:=times weighted.result (Word.bit false vertices)
  (⟨(square.result,limit.result), square.gates+size.gates+depth.gates+weighted.gates+limit.gates⟩ :
    WithGates (Word (v+v) × Word ((w+c)+(v+1))))

private theorem plus_natural (a b : Word w) (room : val a+val b<2^w) :
    val (plus a b false).result.1=val a+val b := by
  have sum:=plus_value a b false
  simp only [bit,Bool.false_eq_true,if_false,Nat.add_zero] at sum
  cases eq:(plus a b false).result.2 <;> simp [eq,bit] at sum <;> omega

def startupWords (b n h : ℕ) :=
  let Λ:=logBudget n h
  let v:=indexBits n
  let off:=1+b+b
  let w:=Λ+off+1
  let d:=b^b*b
  publicWords (fromNat v n) (fromNat w h) (fromNat w v) (fromNat w off) (fromNat (d+1) d)

def startupWordsFee (b n h : ℕ) :=
  (startupWords b n h).gates+4*(indexBits n+(logBudget n h+(1+b+b)+1)+(b^b*b+1)+1)

theorem public_words (b : ℕ) :
    ∃C : ℕ,∀n h : ℕ,let Λ:=logBudget n h
      let v:=indexBits n
      let off:=1+b+b
      let w:=Λ+off+1
      let d:=b^b*b
      let c:=d+1
      let task:=publicWords (fromNat v n) (fromNat w h) (fromNat w v) (fromNat w off) (fromNat c d)
      val task.result.1=n*n ∧ val task.result.2=2*n*(b^b*b*level b n h) ∧
        task.gates+4*(v+w+c+1)≤C*Λ^2 := by
  let off:=1+b+b
  let d:=b^b*b
  let U:=off+d+5
  refine ⟨96*U^2,?_⟩
  intro n h Λ v offset w _ c task
  let vertices:=fromNat v n
  let height:=fromNat w h
  let idLength:=fromNat w v
  let shift:=fromNat w offset
  let factor:=fromNat c d
  have vn:val vertices=n:=fromNat_val _ _ (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
  have vc:val factor=d:=fromNat_val _ _ (by change d<2^(d+1);exact d.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have plus : h+v=Λ:=by dsimp [Λ,v,indexBits,logBudget];omega
  have room : h+v+offset<2^w:=by apply lt_trans _ w.lt_two_pow_self;dsimp [w];omega
  have vh:val height=h:=fromNat_val _ _ (by omega)
  have vi:val idLength=v:=fromNat_val _ _ (by omega)
  have vo:val shift=offset:=fromNat_val _ _ (by omega)
  let size:=Resources.Serial.plus height idLength false
  let depth:=Resources.Serial.plus size.result.1 shift false
  let weighted:=times depth.result.1 factor
  have valSize : val size.result.1=h+v:=by
    rw [show val size.result.1=_ from plus_natural height idLength (by rw [vh,vi];omega),vh,vi]
  have valDepth : val depth.result.1=h+v+offset:=by
    rw [show val depth.result.1=_ from plus_natural size.result.1 shift (by rw [valSize,vo];omega),valSize,vo]
  have valWeighted : val weighted.result=(h+v+offset)*d:=by rw [(times_spec depth.result.1 factor).1,valDepth,vc]
  refine ⟨(times_spec vertices vertices).1.trans (by rw [vn]),?_,?_⟩
  · change val (times weighted.result (Word.bit false vertices)).result=_
    rw [(times_spec ..).1,valWeighted]
    simp only [val,bit,Bool.false_eq_true,if_false,Nat.zero_add,vn,Nat.add_zero]
    dsimp only [v,offset,d,level,indexBits];ring
  · have pos : 1≤Λ:=Nat.succ_pos _
    have Upos : 1≤U:=by dsimp [U];omega
    let x:=U*Λ
    have xl : Λ≤x:=by simpa [x] using Nat.mul_le_mul_right Λ Upos
    have xu : U≤x:=by simpa [x] using Nat.mul_le_mul_left U pos
    have wlim : w≤x:=by
      have more:=Nat.mul_le_mul_right Λ (show 1+(off+1)≤U by dsimp [U];omega)
      have floor:=Nat.mul_le_mul_left (off+1) pos
      change Λ+off+1≤U*Λ
      nlinarith only [more,floor]
    have clim : c≤x:=by dsimp [c];change d+1≤x;dsimp [U] at xu;omega
    have vlim : v+1≤2*x:=by omega
    have vv : v≤x:=by omega
    have a:=(times_spec vertices vertices).2
    have g:=(times_spec depth.result.1 factor).2
    have k:=(times_spec weighted.result (Word.bit false vertices)).2
    have work : task.gates≤5*v*(v+v)+5*w+5*w+5*c*(w+c)+5*(v+1)*((w+c)+(v+1)):=by
      change (times vertices vertices).gates+size.gates+depth.gates+weighted.gates+(times weighted.result (Word.bit false vertices)).gates≤_
      rw [show size.gates=5*w from plus_gates ..,show depth.gates=5*w from plus_gates ..]
      dsimp only [weighted] at *;omega
    have bd : 5*v*(v+v)+5*w+5*w+5*c*(w+c)+5*(v+1)*((w+c)+(v+1))+4*(v+w+c+1)
        ≤5*x*(x+x)+5*x+5*x+5*x*(x+x)+5*(2*x)*((x+x)+2*x)+4*(x+x+x+1):=by gcongr
    apply (Nat.add_le_add_right work _).trans (bd.trans ?_)
    have x2 : x≤x*x:=by simpa using Nat.mul_le_mul_left x (show 1≤x by omega)
    change _≤96*U^2*Λ^2
    have eq : 96*U^2*Λ^2=96*x*x:=by dsimp only [x];ring
    rw [eq];nlinarith only [x2,show 1≤x by omega]

/-- The words read by the horizon-size search and the buffer-full test
are exactly the corresponding width-adjusted initializer outputs. -/
theorem startup_registers (b n h l w : ℕ) (square : n*n<2^l)
    (fits : 2*n*(b^b*b*level b n h)<2^w) :
    let p:=startupWords b n h
    resizeWord l p.result.1=fromNat l (n*n) ∧
    resizeWord w p.result.2=fromNat w (2*n*(b^b*b*level b n h)) := by
  obtain ⟨_,bounds⟩:=public_words b
  obtain ⟨one,two,_⟩:=bounds n h
  intro p
  change val p.result.1=n*n at one
  change val p.result.2=2*n*(b^b*b*level b n h) at two
  exact ⟨word_value_injective l ((resize_word _ _ (one.trans_lt square)).trans (one.trans (fromNat_val _ _ square).symm)),
    word_value_injective w ((resize_word _ _ (two.trans_lt fits)).trans (two.trans (fromNat_val _ _ fits).symm))⟩

end MatchingPTAS.WeightBlocks
