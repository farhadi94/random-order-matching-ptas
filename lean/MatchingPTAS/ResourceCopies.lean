import MatchingPTAS.ResourceHorizons
import MatchingPTAS.ResourceStorage
import MatchingPTAS.WeightRetirement

/-! # Simultaneously live weight blocks, horizon copies and their memory -/
namespace MatchingPTAS.Resources

/-- A confidence integer h can be supplied directly; this parameter dominates
the binary ID width and the logarithms used by both parallel reductions. -/
def logBudget (n h : ℕ) := Nat.log 2 n + h + 1

theorem square_log (n : ℕ) : Nat.log 2 (n^2)+1 ≤ 2*(Nat.log 2 n+1) := by
  let t:=Nat.log 2 n+1
  have bound : n<2^t := Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  have sq : n^2 < 2^(2*t) := calc
    _ < (2^t)^2 := Nat.pow_lt_pow_left bound (by decide)
    _ = _ := by rw [← pow_mul];congr 1;omega
  have h := Nat.log_lt_of_lt_pow' (by dsimp [t];omega : 2*t ≠ 0) sq
  omega

/-- Physical live sets on every residue. The horizon schedule allocates at
most K(log₂(n²)+1) fixed-length copies per such block. -/
theorem live_copy_count {n b : ℕ} (hn : 0<n) (hb : 1<b) (K h : ℕ) (M : ℝ) (hM : 0<M)
    (blocks : Fin b→Finset ℤ)
    (seen : ∀i j,j∈blocks i → (b:ℝ)^((i.val:ℤ)+(b:ℤ)*j+1)≤M)
    (live : ∀i j,j∈blocks i → M/((b:ℝ)*n)<(b:ℝ)^((i.val:ℤ)+(b:ℤ)*j+1)*(b:ℝ)^(b-1)) :
    let copies := (∑i : Fin b,(blocks i).card)*(K*(Nat.log 2 (n^2)+1))
    copies ≤ (2*b*(b+1)*K)*(logBudget n h)^2 := by
  classical
  let Λ:=logBudget n h
  have p : 1≤Λ := by dsimp [Λ,logBudget];omega
  have logb : Nat.log b n+1 ≤ Λ := (Nat.succ_le_succ (Nat.log_anti_left (b:=b) (c:=2) (n:=n) (by decide) (by omega))).trans
    (by dsimp [Λ,logBudget];omega)
  have one (i : Fin b) : (blocks i).card ≤ (b+1)*Λ := calc
    _ ≤ b+Nat.log b n+1 := WeightRetirement.live_block_count hn hb M hM i.val (blocks i) (seen i) (live i)
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left b p]
  have all : (∑i : Fin b,(blocks i).card) ≤ b*((b+1)*Λ) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  have logh : Nat.log 2 (n^2)+1 ≤ 2*Λ := (square_log n).trans
    (Nat.mul_le_mul_left _ (by dsimp [Λ,logBudget];omega))
  exact (Nat.mul_le_mul all (Nat.mul_le_mul_left K logh)).trans_eq (by dsimp [Λ]; ring)

/-- Slot caps are enforced per fixed-length bounded-weight copy. Counting
the actual number of simultaneous copies adds just two logarithmic powers. -/
theorem parallel_memory (n Λ B idBits copies edgeSlots registers width A P Q J : ℕ)
    (positive : 1≤Λ) (labels : idBits≤Λ) (copyBound : copies≤J*Λ^2)
    (edgeBound : edgeSlots≤A*n*Λ^P) (regBound : registers≤A*n*Λ^P) (bits : width≤A*Λ^Q) :
    copies*(((idBits+idBits)+(B+B)+1)*edgeSlots+width*registers) ≤
      (J*(3*A+A^2))*n*Λ^(2+P+Q)*(B+Λ) := by
  have per := storage_budget n Λ B idBits edgeSlots registers width A P Q positive labels edgeBound regBound bits
  exact (Nat.mul_le_mul copyBound per).trans_eq (by simp only [pow_add];ring)

end MatchingPTAS.Resources
