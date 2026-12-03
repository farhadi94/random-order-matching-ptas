import MatchingPTAS.ResourceSerialPower
import MatchingPTAS.ResourceSerialNormalize
import MatchingPTAS.ResourceSerialCursor

namespace MatchingPTAS.Resources.Serial

def ratioWord {w} (x : Word w×Word w) : ℚ := (val x.1:ℚ)/(val x.2:ℚ)

def addRate {w} (x y : Word w×Word w) :=
  let l:=shortProduct x.1 y.2
  let r:=shortProduct y.1 x.2
  let den:=shortProduct x.2 y.2
  let plus:=plus l.result r.result false
  WithGates.mk (plus.result.1,den.result) (l.gates+r.gates+den.gates+plus.gates)

theorem add_rate {w} (x y : Word w×Word w)
    (n:val x.1*val y.2+val y.1*val x.2<2^w) (d:val x.2*val y.2<2^w) :
    let r:=addRate x y
    val r.result.1=val x.1*val y.2+val y.1*val x.2 ∧ val r.result.2=val x.2*val y.2 ∧
      r.gates≤3*(w*(10*(w+w)))+5*w := by
  obtain ⟨a,ca⟩:=short_product x.1 y.2 (by omega)
  obtain ⟨b,cb⟩:=short_product y.1 x.2 (by omega)
  obtain ⟨c,cc⟩:=short_product x.2 y.2 d
  have add:=noCarry (shortProduct x.1 y.2).result (shortProduct y.1 x.2).result (by rw [a,b];exact n)
  rw [a,b] at add
  exact ⟨add,c,(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ca cb) cc) (plus_gates ..).le).trans_eq (by ring)⟩

def sumRates {w} : List (Word w×Word w)→Word w×Word w→ℕ→WithGates (Word w×Word w)
  | [],s,paid=>⟨s,paid⟩
  | x::xs,s,paid=>let next:=addRate s x;sumRates xs next.result (paid+next.gates)

theorem sum_rates {w} (xs : List (Word w×Word w)) (state : Word w×Word w) (paid l i : ℕ)
    (bounded:∀x∈xs,val x.1≤2^l ∧ 0<val x.2 ∧ val x.2≤2^l)
    (old:val state.1≤2^((l+1)*i) ∧ 0<val state.2 ∧ val state.2≤2^((l+1)*i))
    (width:(l+1)*(i+xs.length)<w) :
    let r:=sumRates xs state paid
    ratioWord r.result=ratioWord state+(xs.map ratioWord).sum ∧ 0<val r.result.2 ∧
    r.gates≤paid+xs.length*(3*(w*(10*(w+w)))+5*w) := by
  induction xs generalizing i state paid with
  | nil=>simp [sumRates,old.2.1]
  | cons x xs ih=>
    obtain ⟨xn,xp,xd⟩:=bounded _ List.mem_cons_self
    let F:=2^((l+1)*i)
    let T:=2^((l+1)*(i+1))
    have equal:T=2*(2^l*F):=by dsimp [T,F];rw [Nat.mul_succ,pow_add,pow_succ];ring
    have a:val state.1*val x.2≤F*2^l:=Nat.mul_le_mul old.1 xd
    have b:val x.1*val state.2≤2^l*F:=Nat.mul_le_mul xn old.2.2
    have c:val state.2*val x.2≤F*2^l:=Nat.mul_le_mul old.2.2 xd
    have up:val state.1*val x.2+val x.1*val state.2≤T:=by rw [equal];nlinarith only [a,b]
    have down:val state.2*val x.2≤T:=by rw [equal];nlinarith only [c,Nat.zero_le (F*2^l)]
    have fits:T<2^w:=by
      apply Nat.pow_lt_pow_right (by decide);apply lt_of_le_of_lt _ width
      apply Nat.mul_le_mul_left;rw [List.length_cons];omega
    obtain ⟨nr,dr,g⟩:=add_rate state x (up.trans_lt fits) (down.trans_lt fits)
    let next:=addRate state x
    change val next.result.1=_ at nr;change val next.result.2=_ at dr
    have pd:0<val next.result.2:=dr ▸ Nat.mul_pos old.2.1 xp
    have v:ratioWord next.result=ratioWord state+ratioWord x:=by
      unfold ratioWord;rw [nr,dr];push_cast
      have s0:(val state.2:ℚ)≠0:=Nat.cast_ne_zero.mpr old.2.1.ne'
      have x0:(val x.2:ℚ)≠0:=Nat.cast_ne_zero.mpr xp.ne'
      field_simp
    obtain ⟨res,positive,cost⟩:=ih next.result (paid+next.gates) (i+1)
      (fun a h=>bounded _ (List.mem_cons_of_mem _ h)) ⟨nr.trans_le up,pd,dr.trans_le down⟩
      (by simpa only [List.length_cons,show i+1+xs.length=i+(xs.length+1) by omega] using width)
    refine ⟨?_,positive,cost.trans ?_⟩
    · change ratioWord (sumRates xs next.result _).result=_;rw [res,v];simp [add_assoc]
    · change next.gates≤_ at g;rw [List.length_cons,Nat.succ_mul xs.length];omega

end MatchingPTAS.Resources.Serial
