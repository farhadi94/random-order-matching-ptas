import MatchingPTAS.ResourcePatterns
import MatchingPTAS.SamplingEstimator
import Mathlib.Data.Nat.Log

/-! # Exact precision of rooted-pattern estimates

Clear a single common denominator inside a stage. This keeps the width of
a large signed pattern sum logarithmic in its number of terms. Only the
logarithmically many stage aggregates are subsequently added as fractions.
-/
namespace MatchingPTAS.Resources

def numerator (a d K j : ℕ) (coef : ℤ) : ℤ := coef * (d:ℤ)^j * (a:ℤ)^(K-j)

theorem numerator_exact {a d K j C : ℕ} (pa : 0<a) (pd : 0<d) (pC : 0<C) (hj : j≤K)
    (coef : ℤ) :
    (numerator a d K j coef : ℚ)/((C:ℚ)*(a:ℚ)^K) =
      ((coef:ℚ)/C) / (((a:ℚ)/d)^j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have a0 : (a:ℚ)≠0 := Nat.cast_ne_zero.mpr pa.ne'
  have d0 : (d:ℚ)≠0 := Nat.cast_ne_zero.mpr pd.ne'
  have c0 : (C:ℚ)≠0 := Nat.cast_ne_zero.mpr pC.ne'
  simp [numerator,pow_add,div_pow]
  field_simp

theorem numerator_abs {a d K j : ℕ} (ad : a≤d) (hj : j≤K) (coef : ℤ) :
    |numerator a d K j coef| ≤ |coef| *(d:ℤ)^K := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [numerator,Nat.add_sub_cancel_left,abs_mul,abs_pow,abs_of_nonneg (Int.natCast_nonneg _),pow_add]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ad) _

/-- The estimator for equal clock intervals (including a candidate label)
can be evaluated as one signed integer scan. The exponent j counts all
required distinct physical labels; inactive terms have coefficient zero. -/
theorem stage_estimator {N a d C K : ℕ} (pa : 0<a) (pd : 0<d) (pC : 0<C) (ad : a≤d)
    (coef : Fin N → ℤ) (j : Fin N → ℕ) (hj : ∀ i, j i ≤ K) (A : ℤ) (hA : ∀i,|coef i|≤A) :
    let S := scan (fun i => numerator a d K (j i) (coef i)) N le_rfl 0
    ((S:ℚ)/((C:ℚ)*(a:ℚ)^K) = ∑ i, ((coef i:ℚ)/C)/(((a:ℚ)/d)^(j i))) ∧
      |S| ≤ N*(A*(d:ℤ)^K) := by
  constructor
  · simp only [scan_eq,zero_add,Int.cast_sum,Fin.castLE_refl]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => numerator_exact pa pd pC (hj i) _)
  · simpa using scan_bound (fun i => numerator a d K (j i) (coef i)) (A*(d:ℤ)^K)
      (fun i => (numerator_abs ad (hj i) _).trans (mul_le_mul_of_nonneg_right (hA i) (by positivity)))
      N le_rfl 0

structure SignedFraction where
  num : ℤ
  den : ℕ
  pos : 0 < den

def SignedFraction.val (x : SignedFraction) : ℚ := (x.num:ℚ)/x.den

def SignedFraction.plus (x y : SignedFraction) : SignedFraction :=
  ⟨x.num*y.den + y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩

theorem SignedFraction.plus_val (x y : SignedFraction) : (x.plus y).val = x.val + y.val := by
  have hx : (x.den:ℚ)≠0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hy : (y.den:ℚ)≠0 := Nat.cast_ne_zero.mpr y.pos.ne'
  simp only [SignedFraction.val,SignedFraction.plus,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

def SignedFraction.sum : List SignedFraction → SignedFraction
  | [] => ⟨0,1,by decide⟩
  | x::xs => x.plus (SignedFraction.sum xs)

theorem SignedFraction.sum_val (xs : List SignedFraction) :
    (SignedFraction.sum xs).val = (xs.map SignedFraction.val).sum := by
  induction xs with
  | nil => simp [SignedFraction.sum,SignedFraction.val]
  | cons x xs ih => simp [SignedFraction.sum,plus_val,ih]

theorem SignedFraction.sum_bound (xs : List SignedFraction) (U : ℕ)
    (bound : ∀ x ∈ xs, |x.num| ≤ U ∧ x.den ≤ U) :
    (SignedFraction.sum xs).den ≤ U^xs.length ∧
    |(SignedFraction.sum xs).num| ≤ (xs.length:ℤ) * (U:ℤ)^xs.length := by
  induction xs with
  | nil => simp [SignedFraction.sum]
  | cons x xs ih =>
    obtain ⟨prevD,prevN⟩ := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    obtain ⟨xn,xd⟩ := bound x List.mem_cons_self
    simp only [SignedFraction.sum,SignedFraction.plus,List.length_cons,pow_succ,Nat.cast_add,Nat.cast_one]
    constructor
    · simpa [mul_comm] using Nat.mul_le_mul xd prevD
    · apply (abs_add_le ..).trans
      simp only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      have pd : ((sum xs).den:ℤ) ≤ (U:ℤ)^xs.length := by exact_mod_cast prevD
      have xd' : (x.den:ℤ) ≤ U := by exact_mod_cast xd
      calc
        _ ≤ (U:ℤ)*U^xs.length + ((xs.length:ℤ)*U^xs.length)*U :=
          add_le_add (mul_le_mul xn pd (by positivity) (by positivity)) (mul_le_mul prevN xd' (by positivity) (by positivity))
        _ = _ := by ring

/-- At t stages of width b, each cumulative signed load uses at most
t·b+floor(log₂(t))+1 magnitude bits, plus a sign. -/
theorem SignedFraction.sum_bits (xs : List SignedFraction) (b : ℕ)
    (bound : ∀ x ∈ xs, |x.num| ≤ (2:ℤ)^b ∧ x.den ≤ 2^b) :
    let bits := b*xs.length + (Nat.log 2 xs.length + 1)
    |(SignedFraction.sum xs).num| < (2:ℤ)^bits ∧ (SignedFraction.sum xs).den < 2^bits := by
  obtain ⟨hd,hn⟩ := sum_bound xs (2^b) (fun x hx => ⟨by exact_mod_cast (bound x hx).1,(bound x hx).2⟩)
  have h : xs.length < 2^(Nat.log 2 xs.length+1) := Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  have h' : (xs.length:ℤ) < (2:ℤ)^(Nat.log 2 xs.length+1) := by exact_mod_cast h
  dsimp only
  constructor <;> rw [pow_add,pow_mul]
  · push_cast at hn
    exact hn.trans_lt (by simpa [mul_comm] using mul_lt_mul_of_pos_right h' (show (0:ℤ) < ((2:ℤ)^b)^xs.length by positivity))
  · have p := Nat.one_lt_two_pow (by omega : Nat.log 2 xs.length+1≠0)
    exact hd.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left p (show 0 < (2^b)^xs.length by positivity))

end MatchingPTAS.Resources
