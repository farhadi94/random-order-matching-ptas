import MatchingPTAS.ResourceNeighborScan

/-! # Polylogarithmic bit width of the actual per-vertex sequence of scores

Clear the equal reference/candidate rate a/d and arbitrary positive-denominator
stage multiplier u/v once. Intermediate stage counters use signed numerators.
-/
namespace MatchingPTAS.Resources

def normalized (N : ℤ) (C a d D u v : ℕ) (pC : 0<C) (pa : 0<a) (pv : 0<v) : SignedFraction :=
  ⟨N*d*u,C*a^(D+1)*v,by positivity⟩

theorem normalized_val (N : ℤ) (C a d D u v : ℕ) (pC : 0<C) (pa : 0<a) (pd : 0<d) (pv : 0<v) :
    (normalized N C a d D u v pC pa pv).val =
      (((N:ℚ)/((C:ℚ)*(a:ℚ)^D))/((a:ℚ)/d))*((u:ℚ)/v) := by
  have nz : (a:ℚ)≠0 := Nat.cast_ne_zero.mpr pa.ne'
  have cz : (C:ℚ)≠0 := Nat.cast_ne_zero.mpr pC.ne'
  have dz : (d:ℚ)≠0 := Nat.cast_ne_zero.mpr pd.ne'
  have vz : (v:ℚ)≠0 := Nat.cast_ne_zero.mpr pv.ne'
  simp only [normalized,SignedFraction.val,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,pow_succ]
  field_simp

/-- B magnitude bits per stage suffice, where B is affine in L and depends
only on the fixed support and coefficient constants. copyCount is the
candidate interval length and m is the stored reference array length. -/
theorem normalized_bits (N : ℤ) {C a d D u v A c L m copyCount : ℕ} (pC : 0<C) (pa : 0<a) (pv : 0<v)
    (hrow : |N| ≤ (copyCount:ℤ)*((D+1:ℕ)*((m+1:ℤ)^D*((A:ℤ)*(d:ℤ)^D))))
    (hJ : copyCount≤2^L) (hm : m+1≤2^L) (hd : d≤2^L) (ha : a≤d) (hu : u≤2^L) (hv : v≤2^L)
    (hD : D+1≤2^c) (hA : A≤2^c) (hC : C≤2^c) :
    let B:=2*c+(2*D+3)*L
    let z:=normalized N C a d D u v pC pa pv
    |z.num|≤(2:ℤ)^B ∧ z.den≤2^B := by
  have nn : N.natAbs≤copyCount*((D+1)*((m+1)^D*(A*d^D))) := by
    have h : (N.natAbs:ℤ)≤((copyCount*((D+1)*((m+1)^D*(A*d^D))):ℕ):ℤ) := by
      push_cast;simpa using hrow
    exact_mod_cast h
  have mPow := Nat.pow_le_pow_left hm D
  have dPow := Nat.pow_le_pow_left hd D
  have prod := Nat.mul_le_mul (Nat.mul_le_mul (nn.trans (Nat.mul_le_mul hJ (Nat.mul_le_mul hD
      (Nat.mul_le_mul mPow (Nat.mul_le_mul hA dPow))))) hd) hu
  have powN : 2^L*(2^c*((2^L)^D*(2^c*(2^L)^D)))*2^L*2^L = 2^(2*c+(2*D+3)*L) := by
    simp only [←pow_mul,←pow_add]
    congr 1;ring
  have den := Nat.mul_le_mul (Nat.mul_le_mul hC (Nat.pow_le_pow_left (ha.trans hd) (D+1))) hv
  have powD : 2^c*(2^L)^(D+1)*2^L ≤ 2^(2*c+(2*D+3)*L) := by
    simp only [←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide);nlinarith
  dsimp only
  constructor
  · change |N*(d:ℤ)*u|≤(2:ℤ)^_
    rw [←Int.natCast_natAbs]
    exact_mod_cast (by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using prod.trans_eq powN :
      (N*(d:ℤ)*u).natAbs≤2^(2*c+(2*D+3)*L))
  · exact den.trans powD

/-- Across at most K L stages with O(L)-bit stage fractions, both registers
of every accumulated signed vertex load use O(L²) bits. -/
theorem cumulative_bits (xs : List SignedFraction) (K L A : ℕ) (pL : 0<L) (stages : xs.length≤K*L)
    (each : ∀x∈xs,|x.num|≤(2:ℤ)^(A*L) ∧ x.den≤2^(A*L)) :
    let B:=(A*K+K+1)*L^2
    |(SignedFraction.sum xs).num|<(2:ℤ)^B ∧ (SignedFraction.sum xs).den<2^B := by
  obtain ⟨un,ud⟩ := SignedFraction.sum_bits xs (A*L) each
  have rest : Nat.log 2 xs.length≤xs.length := Nat.log_le_self _ _
  have main := Nat.mul_le_mul_left (A*L) stages
  have sq : L≤L*L := by simpa using Nat.mul_le_mul_left L pL
  have mult := Nat.mul_le_mul_left K sq
  have width : A*L*xs.length+(Nat.log 2 xs.length+1)≤(A*K+K+1)*L^2 := by
    rw [pow_two];nlinarith [show 1≤L*L from Nat.mul_pos pL pL]
  exact ⟨un.trans_le (pow_le_pow_right₀ (by norm_num) width),ud.trans_le (Nat.pow_le_pow_right (by decide) width)⟩

end MatchingPTAS.Resources
