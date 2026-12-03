import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourceSerialWide

namespace MatchingPTAS.Resources.Serial

theorem join_val {b a} (h : Word a) (l : Word b) : val (join h l)=val h+2^a*val l := by
  induction h with
  | nil=>simp [join,val]
  | bit x s ih=>simp only [join,val,ih,pow_succ];ring

theorem rejoin (b a : ℕ) (x : Word (b+a)) : join (splitWord b a x).1 (splitWord b a x).2=x := by
  induction a with
  | zero=>rfl
  | succ a ih=>cases x with | bit h s=>simp [splitWord,join,ih]

theorem low_exact {h l : ℕ} (x : Word (h+l)) (range : val x<2^l) : val (splitWord h l x).1=val x:=by
  have eq:=join_val (splitWord h l x).1 (splitWord h l x).2
  rw [rejoin] at eq
  by_cases hz:val (splitWord h l x).2=0
  · rw [hz,Nat.mul_zero,Nat.add_zero] at eq;exact eq.symm
  · have big : 2^l≤2^l*val (splitWord h l x).2:=Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
    omega

def shortProduct {w} (x y : Word w) : WithGates (Word w) :=
  let z:=multiply x y
  ⟨(splitWord w w z.result).1,z.gates⟩

theorem short_product {w} (x y : Word w) (fits : val x*val y<2^w) :
    val (shortProduct x y).result=val x*val y ∧ (shortProduct x y).gates≤w*(10*(w+w)):=by
  obtain ⟨v,c⟩:=long_product x y
  exact ⟨(low_exact _ (v.trans_lt fits)).trans v,c⟩

def scalePower {w} (factor : Word w) : ℕ→Word w→ℕ→WithGates (Word w)
  | 0,x,spent=>⟨x,spent⟩
  | j+1,x,spent=>let p:=shortProduct x factor;scalePower factor j p.result (spent+p.gates)

theorem scale_power {w} (factor x : Word w) (j spent : ℕ) (positive : 1≤val factor)
    (fits : val x*(val factor)^j<2^w) :
    val (scalePower factor j x spent).result=val x*(val factor)^j ∧
    (scalePower factor j x spent).gates≤spent+j*(w*(10*(w+w))) := by
  induction j generalizing x spent with
  | zero=>simp [scalePower]
  | succ j ih=>
    have p : 1≤(val factor)^j:=Nat.one_le_pow _ _ positive
    have f : val x*val factor<2^w:=by
      have e:=Nat.mul_le_mul_left (val x*val factor) p
      rw [Nat.mul_one] at e
      apply e.trans_lt;simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm (val factor) ((val factor)^j)] using fits
    obtain ⟨v,c⟩:=short_product x factor f
    obtain ⟨eq,work⟩:=ih (shortProduct x factor).result (spent+(shortProduct x factor).gates) (by
      rw [v];simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm (val factor) ((val factor)^j)] using fits)
    refine ⟨?_,work.trans ?_⟩
    · simp only [scalePower];rw [eq,v,pow_succ];ring
    · rw [show (j+1)*(w*(10*(w+w)))=j*(w*(10*(w+w)))+w*(10*(w+w)) by ring];omega

end MatchingPTAS.Resources.Serial
