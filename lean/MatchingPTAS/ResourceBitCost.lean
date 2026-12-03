import MatchingPTAS.ResourceTape

/-! # Worst-case fair-bit consumption of adaptive, truncated samplers -/
namespace MatchingPTAS.Resources

/-- Read bits in decreasing significance, updating just one binary accumulator. -/
def readBinary {k : ℕ} (bits : Fin k→Fin 2) (j : ℕ) (limit : j≤k) (acc : ℕ) : ℕ :=
  match j with
  | 0 => acc
  | j+1 => readBinary bits j (by omega) (2*acc+(bits ⟨j,limit⟩).val)

theorem readBinary_exact {k} (bits : Fin k→Fin 2) (j) (h : j≤k) (acc) :
    readBinary bits j h acc =
      2^j*acc + ∑ i : Fin j,(bits (i.castLE h)).val*2^i.val := by
  induction j generalizing acc with
  | zero => simp [readBinary]
  | succ j ih =>
    rw [readBinary,ih,Fin.sum_univ_castSucc,pow_succ]
    have hc (i : Fin j) : i.castSucc.castLE h = i.castLE (by omega) := rfl
    have last : (Fin.last j).castLE h = (⟨j,h⟩ : Fin k) := rfl
    simp_rw [hc,last]; simp only [Fin.val_last,Fin.val_castSucc]
    ring

/-- The operational bit reader computes exactly the word used by the previously
proved uniform word law. Every intermediate accumulator fits k bits. -/
theorem readBinary_word {k} (bits : Fin k→Fin 2) :
    readBinary bits k le_rfl 0 = (finFunctionFinEquiv bits).val := by
  rw [readBinary_exact,finFunctionFinEquiv_apply]
  simp

theorem binary_register {k j} (hj : j<k) {acc : ℕ} (h : acc<2^j) (bit : Fin 2) :
    2*acc+bit.val < 2^(j+1) ∧ 2*acc+bit.val < 2^k := by
  have hb := bit.isLt
  have next : 2*acc+bit.val<2^(j+1) := by rw [pow_succ];omega
  exact ⟨next,next.trans_le (Nat.pow_le_pow_right (by decide) hj)⟩

namespace CoinPlan
variable {A : Type*}

/-- Charge every possible retry, including the final one of a failed request. -/
def worstBits {N : ℕ} (tree : CoinPlan A N) (t : ℕ) : ℕ :=
  match tree with
  | .done _ => 0
  | .request _ d _ _ next => t*wordBits d + max (worstBits (next true) t) (worstBits (next false) t)

def widthBound {N : ℕ} (tree : CoinPlan A N) (b : ℕ) : Prop :=
  match tree with
  | .done _ => True
  | .request _ d _ _ next => d≤2^b ∧ ∀ z,widthBound (next z) b

theorem worstBits_le {N : ℕ} (tree : CoinPlan A N) (t b : ℕ) (fit : widthBound tree b) :
    worstBits tree t ≤ N*(t*b) := by
  induction tree with
  | done x => exact Nat.zero_le _
  | @request N a d ha hd next ih =>
    obtain ⟨bound,desc⟩ := fit
    have one := Nat.mul_le_mul_left t (wordBits_le bound)
    have future := max_le (ih true (desc true)) (ih false (desc false))
    exact (Nat.add_le_add one future).trans_eq (by ring)

/-- One confidence choice supplies both the deterministic bit bound and the
success-probability bound, for arbitrary adaptive rational-coin requests. -/
theorem adaptive_bit_budget {N : ℕ} (tree : CoinPlan A N) (m h b : ℕ) (calls : N≤2^m)
    (fit : widthBound tree b) (f : A→ℝ) (range : ∀x,0≤f x ∧ f x≤1) :
    worstBits tree (m+h) ≤ N*((m+h)*b) ∧
    exactMean tree f - (1/2:ℝ)^h ≤ cappedMean tree (m+h) f :=
  ⟨worstBits_le tree _ _ fit,confidence_bits tree m h calls f range⟩

end CoinPlan
end MatchingPTAS.Resources
