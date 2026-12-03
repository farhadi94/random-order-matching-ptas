import MatchingPTAS.ResourceSerialArithmetic
/-! # Bounded bit cost for rational reduction by Euclid's algorithm
Two remainder steps halve the current divisor, even if the dividend was
originally smaller. The counter is in tail position on every nonterminal step. -/
namespace MatchingPTAS.Resources.Serial

theorem division_remainder {w n} (d : Word w) (x : Word n) (hd : 0<val d) :
    val (divide d x).result.2=val x%val d := by
  obtain ⟨eq,lt,_⟩:=divide_spec d hd x
  rw [←eq,Nat.add_mod];simp [Nat.mod_eq_of_lt lt]

theorem twice_mod_le (a b : ℕ) (hb : 0<b) (h : b≤a) : 2*(a%b)≤a := by
  have r:=Nat.mod_lt a hb
  have one : 1≤a/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using h)
  have bq:=Nat.mul_le_mul_left b one
  have eq:=Nat.mod_add_div a b
  simp only [Nat.mul_one] at bq;omega

private def zeroTest {w} (x : Word w) := difference (zero w) x

private theorem is_zero {w} (x : Word w) :
    ((zeroTest x).result.2=true ↔ val x=0) ∧ (zeroTest x).gates=6*w := by
  obtain ⟨cp,_,c⟩:=difference_spec (zero w) x
  simpa [zeroTest] using And.intro cp c

def euclid {w : ℕ} : (fuel : ℕ) → Word w → Word w → ℕ → WithGates (Word w)
  | 0,x,_,spent=>⟨x,spent⟩
  | fuel+1,x,y,spent=>
    let q:=zeroTest y
    if q.result.2 then ⟨x,spent+q.gates⟩ else
      let next:=divide y x
      euclid fuel y next.result.2 (spent+q.gates+next.gates)

theorem euclid_cost {w} (fuel : ℕ) (x y : Word w) (spent : ℕ) :
    (euclid fuel x y spent).gates≤spent+fuel*(6*w+w*(6*(w+1))) := by
  induction fuel generalizing x y spent with
  | zero=>simp [euclid]
  | succ f ih=>
    obtain ⟨z,c⟩:=is_zero y
    by_cases dry : val y=0
    · simp [euclid,z.2 dry,c,Nat.succ_mul];omega
    · have nz : (zeroTest y).result.2=false:=by cases e:(zeroTest y).result.2;rfl;exact (dry (z.1 e)).elim
      have d:=(divide_spec y (by omega) x).2.2
      simp only [euclid,nz,Bool.false_eq_true,↓reduceIte,c,d]
      exact (ih y (divide y x).result.2 _).trans (by ring_nf;omega)

private theorem gcd_swap_remainder {w} (a b : Word w) (pos : 0<val b) :
    (val b).gcd (val (divide b a).result.2)=(val a).gcd (val b) := by
  rw [division_remainder _ _ pos,Nat.gcd_comm (val b) (val a%val b),←Nat.gcd_rec,
    Nat.gcd_comm (val b) (val a)]

theorem euclid_value {w} (b : ℕ) (x y : Word w) (spent : ℕ) (size : val y<2^b) :
    val (euclid (2*b+1) x y spent).result=(val x).gcd (val y) := by
  induction b generalizing x y spent with
  | zero=>
    have dry : val y=0:=by simp only [pow_zero] at size;omega
    simp [euclid,(is_zero y).1.2 dry,dry]
  | succ b ih=>
    rw [show 2*(b+1)+1=(2*b+1)+1+1 by omega]
    by_cases dry : val y=0
    · simp [euclid,(is_zero y).1.2 dry,dry]
    · have nz : (zeroTest y).result.2=false:=by cases eq:(zeroTest y).result.2;rfl;exact (dry ((is_zero y).1.1 eq)).elim
      have ypos : 0<val y:=by omega
      let r:=(divide y x).result.2
      have rlt : val r<val y:=(divide_spec y ypos x).2.1
      have g:=gcd_swap_remainder x y ypos
      change (val y).gcd (val r)=_ at g
      simp only [euclid,nz,Bool.false_eq_true,↓reduceIte]
      by_cases endHere : val r=0
      · have e : (zeroTest r).result.2=true:=(is_zero r).1.2 endHere
        change val ((if (zeroTest r).result.2 then _ else _) : WithGates (Word w)).result=_
        rw [e];simp only [↓reduceIte];simpa only [endHere,Nat.gcd_zero_right] using g
      · have rpos : 0<val r:=by omega
        have rn : (zeroTest r).result.2=false:=by cases eq:(zeroTest r).result.2;rfl;exact (endHere ((is_zero r).1.1 eq)).elim
        have half:=twice_mod_le (val y) (val r) rpos rlt.le
        have bound : val (divide r y).result.2<2^b:=by
          rw [division_remainder _ _ rpos];rw [pow_succ] at size;omega
        change val ((if (zeroTest r).result.2 then _ else _) : WithGates (Word w)).result=_
        rw [rn];simp only [Bool.false_eq_true,↓reduceIte]
        exact (ih r (divide r y).result.2 _ bound).trans ((gcd_swap_remainder y r rpos).trans g)

/-- Full exact gcd for any two w-bit inputs, including zero. -/
theorem gcd_budget {w} (x y : Word w) :
    val (euclid (2*w+1) x y 0).result=(val x).gcd (val y) ∧
    (euclid (2*w+1) x y 0).gates≤(2*w+1)*(6*w+w*(6*(w+1))) :=
  ⟨euclid_value w x y 0 (val_lt y),by simpa using euclid_cost (2*w+1) x y 0⟩

end MatchingPTAS.Resources.Serial
