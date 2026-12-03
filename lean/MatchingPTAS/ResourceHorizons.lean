import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # The exact integer horizon schedule and its logarithmic number of copies -/
namespace MatchingPTAS.Resources

/-- For x>0 this is ceil(x/K), including exactly divisible x. -/
def stride (K x : ℕ) := (x-1)/K+1

def horizon (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => horizon K i + stride K (horizon K i)

theorem horizon_increasing (K : ℕ) : StrictMono (horizon K) :=
  strictMono_nat_of_lt_succ fun i => by simp [horizon,stride]

theorem stride_covers {K x : ℕ} (positive : 0<K) (px : 0<x) : x ≤ K*stride K x := by
  have rem := Nat.mod_lt (x-1) positive
  have div := Nat.mod_add_div (x-1) K
  unfold stride; rw [Nat.mul_add]; omega

theorem horizon_block (K i j : ℕ) :
    horizon K i + j*stride K (horizon K i) ≤ horizon K (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have monotone : horizon K i ≤ horizon K (i+j) := (horizon_increasing K).monotone (by omega)
    have rise : stride K (horizon K i) ≤ stride K (horizon K (i+j)) :=
      Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right monotone _))
    rw [Nat.succ_mul,show i+(j+1)=i+j+1 by omega,horizon]
    omega

theorem horizon_doubles (K : ℕ) (positive : 0<K) (j : ℕ) : 2^j ≤ horizon K (K*j) := by
  induction j with
  | zero => simp [horizon]
  | succ j ih =>
    let x := horizon K (K*j)
    have hx : 0<x := (by simp [horizon] : 0<horizon K 0).trans_le
      ((horizon_increasing K).monotone (Nat.zero_le _))
    have cover := stride_covers positive hx
    have jump := horizon_block K (K*j) K
    rw [Nat.mul_succ,pow_succ]; dsimp [x] at cover; omega

/-- An upper bound Top is enough to instantiate all copies ahead of the input.
For every actual m>0 its last completed prefix N omits at most N/K records.
The number of simultaneously required lengths is ≤K·(floor(log₂ Top)+1). -/
theorem completed_horizon (K Top m : ℕ) (pK : 0<K) (pm : 0<m) (mt : m≤Top) :
    ∃ i<K*(Nat.log 2 Top+1), let N:=horizon K i
      N≤m ∧ m<horizon K (i+1) ∧ K*(m-N)≤N := by
  let cap := K*(Nat.log 2 Top+1)
  have crossing : m < horizon K cap :=
    (mt.trans_lt (Nat.lt_pow_succ_log_self (b:=2) (by decide) Top)).trans_le
      (horizon_doubles K pK _)
  let ex : ∃ j,m<horizon K j := ⟨cap,crossing⟩
  let j := Nat.find ex
  have upper : j≤cap := Nat.find_min' ex crossing
  have hj : m<horizon K j := Nat.find_spec ex
  have nonzero : j≠0 := by intro eq; rw [eq] at hj; simp only [horizon] at hj; omega
  obtain ⟨i,ji⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have ilt : i<j := by omega
  have prev : horizon K i≤m := Nat.le_of_not_gt (Nat.find_min ex ilt)
  have next : m<horizon K (i+1) := by simpa only [ji] using hj
  refine ⟨i,by change i<cap;omega,prev,next,?_⟩
  let N := horizon K i
  have h : m-N ≤ (N-1)/K := by change m<N+((N-1)/K+1) at next; omega
  have prod := Nat.mul_le_mul_left K h
  exact prod.trans ((Nat.mul_div_le (N-1) K).trans (Nat.sub_le _ _))

end MatchingPTAS.Resources
