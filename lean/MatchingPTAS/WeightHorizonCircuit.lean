import MatchingPTAS.PrefixGridArithmetic
import MatchingPTAS.ResourceSerialCoins
import MatchingPTAS.ResourceHorizons

/-! A binary register suffices to generate every public prefix length.
The update is one subtraction, one division by a fixed integer, and one
addition. It implements the same ceiling recurrence as the prefix bank. -/
namespace MatchingPTAS.UnknownLength
open Resources Resources.Serial LengthGrid

theorem ceil_horizon {K x : ℕ} (pos : 0<K) (live : 0<x) :
    ⌈(1+1/(K:ℝ))*(x:ℝ)⌉₊=x+(x-1)/K+1 := by
  let q:=(x-1)/K
  have down : q*K<x:=(Nat.div_mul_le_self (x-1) K).trans_lt (by omega)
  have up : x≤(q+1)*K:=by
    have rem:=Nat.mod_lt (x-1) pos
    have sum:=Nat.mod_add_div (x-1) K
    rw [Nat.mul_comm K] at sum
    change x≤(q+1)*K
    rw [Nat.add_mul,Nat.one_mul]
    dsimp [q];omega
  have pk : (0:ℝ)<K:=by exact_mod_cast pos
  have h₁ : (q:ℝ)<(x:ℝ)/K:=(lt_div_iff₀ pk).2 (by exact_mod_cast down)
  have h₂ : (x:ℝ)/K≤(q:ℝ)+1:=(div_le_iff₀ pk).2 (by exact_mod_cast up)
  apply (Nat.ceil_eq_iff (n:=x+(x-1)/K+1) (Nat.succ_ne_zero _)).2
  rw [Nat.add_sub_cancel]
  push_cast
  rw [show (1+1/(K:ℝ))*(x:ℝ)=x+x/K by ring]
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem implemented_horizons {K : ℕ} (pos : 0<K) (j : ℕ) :
    horizon K j=lengthAt (1+1/(K:ℝ)) j := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    have live : 0<horizon K j:=(by decide : 0<1).trans_le ((horizon_increasing K).monotone (Nat.zero_le j))
    rw [lengthAt,←ih,ceil_horizon pos live,horizon,stride];omega

def horizonWord {w k : ℕ} (d : Word k) (x : Word w) : WithGates (Word w) :=
  let s:=difference x (fromNat w 1)
  let q:=divide d s.result.1
  let a:=plus x q.result.1 true
  ⟨a.result.1,s.gates+q.gates+a.gates⟩

theorem horizon_word {w k : ℕ} (d : Word k) (x : Word w) (pos : 0<val d) (live : 0<val x)
    (fit : val x+(val x-1)/(val d)+1<2^w) :
    val (horizonWord d x).result=⌈(1+1/(val d:ℝ))*(val x:ℝ)⌉₊ ∧
      (horizonWord d x).gates=6*w+w*(6*(k+1))+5*w := by
  let s:=difference x (fromNat w 1)
  let q:=divide d s.result.1
  let a:=plus x q.result.1 true
  have one:=fromNat_val w 1 (lt_of_le_of_lt live (val_lt x))
  obtain ⟨ok,sub,cost⟩:=difference_spec x (fromNat w 1)
  have v : val s.result.1=val x-1:=by rw [sub (ok.mpr (by omega)),one]
  obtain ⟨eq,rem,divCost⟩:=divide_spec d pos s.result.1
  change val q.result.1*val d+val q.result.2=val s.result.1 at eq
  have quo : val q.result.1=(val x-1)/(val d):=by
    rw [←v,←eq,Nat.mul_comm (val q.result.1),Nat.mul_add_div pos,Nat.div_eq_of_lt rem,Nat.add_zero]
  have av:=plus_value x q.result.1 true
  change val a.result.1+2^w*bit a.result.2=val x+val q.result.1+1 at av
  rw [quo] at av
  have carry : a.result.2=false:=by
    cases h:a.result.2
    · rfl
    · simp only [h,bit,if_true,mul_one] at av
      omega
  simp only [carry,bit,Bool.false_eq_true,if_false,mul_zero,Nat.add_zero] at av
  refine ⟨av.trans (ceil_horizon pos live).symm,?_⟩
  change s.gates+q.gates+a.gates=_
  rw [show s.gates=6*w from cost,show q.gates=w*(6*(k+1)) from divCost,show a.gates=5*w from plus_gates ..]

end MatchingPTAS.UnknownLength
