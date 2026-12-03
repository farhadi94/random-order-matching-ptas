import MatchingPTAS.ResourcePriceCallback

/-! # Exact compilation of the three rational price-iteration parameters -/
namespace MatchingPTAS.Resources
variable {k b : ℕ}

/-- Use one denominator for the step, regularizer, and penalty. These
parameters depend on epsilon, the bounded weight scale and degree cutoff. -/
def installGrid (r : TestRecipe k b) (W d : ℕ) (tau : ℚ) (steps : ℕ) : TestRecipe k b :=
  let m:=4*tau/(W:ℚ)
  let K:=1/tau
  let a:=1/(m+K*d)
  {r with
    newCutoff := d
    priceLimit := W
    tau := tau
    common := a.den*m.den*K.den
    step := a.num.toNat*m.den*K.den
    reg := m.num.toNat*a.den*K.den
    penalty := K.num.toNat*a.den*m.den
    iterations := steps}

private theorem scaled_ratio (x : ℚ) (hx : 0≤x) (m : ℕ) (hm : 0<m) :
    ((x.num.toNat*m:ℕ):ℝ)/((x.den*m:ℕ):ℝ)=(x:ℝ) := by
  have sign := Rat.num_nonneg.mpr hx
  have nz : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [Nat.cast_mul,mul_div_mul_right _ _ nz]
  rw [←Int.cast_natCast,Int.toNat_of_nonneg sign,Rat.cast_def]

theorem installed_grid (r : TestRecipe k b) (W d : ℕ) (tau : ℚ) (steps : ℕ) (Wt : 0<W) (tt : 0<tau) :
    let v:=installGrid r W d tau steps
    let m:=4*(tau:ℝ)/W
    let K:=1/(tau:ℝ)
    0<v.common ∧ (v.step:ℝ)/v.common=1/(m+K*d) ∧ (v.reg:ℝ)/v.common=m ∧ (v.penalty:ℝ)/v.common=K := by
  let mu:=4*tau/(W:ℚ)
  let K:=1/tau
  let s:=1/(mu+K*d)
  have mup : 0<mu := by dsimp [mu];positivity
  have kp : 0<K := by dsimp [K];positivity
  have sp : 0<s := by dsimp [s];positivity
  have A := scaled_ratio s sp.le (mu.den*K.den) (Nat.mul_pos mu.den_pos K.den_pos)
  have U := scaled_ratio mu mup.le (s.den*K.den) (Nat.mul_pos s.den_pos K.den_pos)
  have P := scaled_ratio K kp.le (s.den*mu.den) (Nat.mul_pos s.den_pos mu.den_pos)
  intro v m kx
  refine ⟨Nat.mul_pos (Nat.mul_pos s.den_pos mu.den_pos) K.den_pos,?_,?_,?_⟩
  · simpa only [v,installGrid,s,mu,K,m,kx,Nat.mul_assoc,Rat.cast_div,Rat.cast_mul,Rat.cast_add,
      Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using A
  · simpa [v,installGrid,s,mu,K,m,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using U
  · change ((K.num.toNat*s.den*mu.den:ℕ):ℝ)/((s.den*mu.den*K.den:ℕ):ℝ)=1/(tau:ℝ)
    have e : (K:ℝ)=1/(tau:ℝ) := by simp only [K,Rat.cast_div,Rat.cast_one]
    rw [←e]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using P

end MatchingPTAS.Resources
