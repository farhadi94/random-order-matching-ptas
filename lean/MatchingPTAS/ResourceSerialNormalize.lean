import MatchingPTAS.ResourceSerialGCD
import MatchingPTAS.WeightRouterRegisters
import Mathlib.Data.Rat.Lemmas

/-! Exact reduction of a nonnegative rational in two word registers.
The width is the measured width of the operands. Euclid's algorithm and
the two exact divisions use the same serial divider. -/
namespace MatchingPTAS.Resources.Serial

def normalizeWords {w : ℕ} (x d : Word w) : WithGates (Word w × Word w) :=
  let g := euclid (2*w+1) x d 0
  let a := divide g.result x
  let b := divide g.result d
  ⟨(a.result.1,b.result.1),g.gates+a.gates+b.gates⟩

theorem quotient_value {w n : ℕ} (d : Word w) (x : Word n) (hd : 0 < val d) :
    val (divide d x).result.1 = val x / val d := by
  obtain ⟨eq,lt,_⟩ := divide_spec d hd x
  rw [←eq, Nat.mul_comm (val (divide d x).result.1) (val d), Nat.mul_add_div hd,
    Nat.div_eq_of_lt lt, Nat.add_zero]

theorem normalize_words {w : ℕ} (x d : Word w) (hd : 0 < val d) :
    let r := (val x : ℚ) / val d
    let z := normalizeWords x d
    val z.result.1 = r.num.natAbs ∧ val z.result.2 = r.den ∧
    z.gates ≤ (2*w+1)*(6*w+w*(6*(w+1)))+2*(w*(6*(w+1))) := by
  intro r z
  let g := euclid (2*w+1) x d 0
  have ⟨ge,work⟩ := gcd_budget x d
  have gp : 0 < val g.result := ge ▸ Nat.gcd_pos_of_pos_right _ hd
  have rep : r = Rat.normalize (val x : ℤ) (val d) hd.ne' := by
    rw [Rat.normalize_eq_mkRat, Rat.mkRat_eq_div]
    rfl
  refine ⟨?_,?_,?_⟩
  · change val (divide g.result x).result.1 = _
    rw [quotient_value _ _ gp, rep, Rat.num_normalize, Int.natAbs_natCast, Int.ofNat_ediv_ofNat,
      Int.natAbs_natCast, show val g.result = _ from ge]
  · change val (divide g.result d).result.1 = _
    rw [quotient_value _ _ gp, rep, Rat.den_normalize, Int.natAbs_natCast,
      show val g.result = _ from ge]
  · change g.gates + (divide g.result x).gates + (divide g.result d).gates ≤ _
    rw [(divide_spec _ gp _).2.2, (divide_spec _ gp _).2.2]
    change g.gates ≤ _ at work
    omega

end MatchingPTAS.Resources.Serial
