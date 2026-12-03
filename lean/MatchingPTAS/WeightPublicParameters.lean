import MatchingPTAS.ConfidenceAllocation
import MatchingPTAS.PrefixGridArithmetic

/-! Uniform public parameters for the two outer reductions. -/
namespace MatchingPTAS.WeightBlocks
open Resources UnknownLength

theorem public_parameters (b : ℕ) (hb : 1<b) :
    ∃D : ℕ, ∀n h : ℕ, 0<n →
      let Λ := logBudget n h
      let W := b^b
      let f := 1+(1/(b:ℝ))/(W:ℝ)
      0<Λ ∧ n≤2^Λ ∧ n*n<2^(3*Λ) ∧ 3*Λ≤D*Λ ∧ bankSize n f≤D*Λ ∧
        2*n*(W*b*level b n h)≤D*n*Λ := by
  let W := b^b
  let f := 1+(1/(b:ℝ))/(W:ℝ)
  have bpos : 0<b := by omega
  have wp : 0<W := Nat.pow_pos bpos
  have fp : 1<f := by
    dsimp [f];apply lt_add_of_pos_right;positivity
  obtain ⟨k,_,power⟩ := exists_nat_pow_near (x:=(2:ℝ)) (by norm_num) fp
  let D := 3+(2*(k+1)+1)+2*W*b*(2*b+2)
  refine ⟨D,?_⟩
  intro n h hn Λ
  change 0<Λ ∧ n≤2^Λ ∧ n*n<2^(3*Λ) ∧ 3*Λ≤D*Λ ∧ bankSize n f≤D*Λ ∧ _≤D*n*Λ
  have pos : 0<Λ := Nat.succ_pos _
  have base : Nat.log 2 n+1≤Λ := by dsimp [Λ,logBudget];omega
  have labels : n<2^Λ := (Nat.lt_pow_succ_log_self (by decide) n).trans_le (Nat.pow_le_pow_right (by decide) base)
  have size : n*n<2^(3*Λ) := calc
    _ < (2^Λ)*(2^Λ) := Nat.mul_lt_mul_of_lt_of_le labels labels.le (by positivity)
    _ = 2^(2*Λ) := by rw [two_mul,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have sn : 1≤n*n := Nat.mul_pos hn hn
  have raw := bank_size_bound n (k+1) f fp power.le
  rw [max_eq_right sn,←pow_two] at raw
  have logSq : Nat.log 2 (n^2)+1≤2*Λ := (square_log n).trans (Nat.mul_le_mul_left 2 base)
  have jobs : bankSize n f≤(2*(k+1)+1)*Λ := by
    apply raw.trans
    have times := Nat.mul_le_mul_left (k+1) logSq
    nlinarith only [times,pos]
  have stages : level b n h≤(2*b+2)*Λ := by
    have pay := Nat.mul_le_mul_left (2*b+1) (show 1≤Λ by omega)
    change h+(1+b+b)+(Nat.log 2 n+1)≤_
    have val : Λ=Nat.log 2 n+h+1 := rfl
    nlinarith only [pay,val]
  refine ⟨pos,labels.le,size,Nat.mul_le_mul_right _ (by dsimp [D];omega),
    jobs.trans (Nat.mul_le_mul_right _ (by dsimp [D];omega)),?_⟩
  have mult := Nat.mul_le_mul_left (2*n*(W*b)) stages
  calc
    _ ≤ (2*W*b*(2*b+2))*n*Λ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using mult
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [D];omega))

end MatchingPTAS.WeightBlocks
