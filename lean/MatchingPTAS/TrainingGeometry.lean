import MatchingPTAS.TrainingHorizon

/-! Rounding a real degree scale to twice its ceiling leaves room for the
third-window test while giving the integer cutoff needed by the estimator. -/
namespace MatchingPTAS.Concentration

def degreeBound (D : ℚ) : ℕ := 2*⌈D⌉₊

theorem rounding_step {D d : ℚ} {N₀ : ℕ} (floorD : (N₀:ℚ)≤d) (large : 2≤d)
    (down : d≤D) (close : 3*D/4≤d) :
    N₀≤degreeBound d ∧ 0<degreeBound d ∧ degreeBound d≤degreeBound D ∧
    (degreeBound D:ℝ)/4≤(d:ℝ) ∧ (d:ℝ)≤degreeBound D ∧
    (degreeBound D:ℝ)/4≤(D:ℝ) ∧ (d:ℝ)≤((degreeBound d/2:ℕ):ℝ) ∧
    (degreeBound D:ℝ)≤4*(D:ℝ) := by
  have cd := Nat.le_ceil d
  have cD := Nat.le_ceil D
  have upper := Nat.ceil_lt_add_one (show 0≤D by linarith)
  have mono := Nat.ceil_mono down
  have lo : N₀≤⌈d⌉₊ := by exact_mod_cast floorD.trans cd
  have pos : 0<⌈d⌉₊ := by exact_mod_cast (show (0:ℚ)<(⌈d⌉₊:ℚ) by linarith)
  have eq : degreeBound d / 2=⌈d⌉₊ := by simp [degreeBound]
  have top : ((degreeBound D:ℕ):ℚ) = 2*⌈D⌉₊ := by simp [degreeBound]
  have mid : (degreeBound D:ℚ)/4≤d := by rw [top];linarith
  have right : d≤(degreeBound D:ℚ) := by rw [top];linarith
  have cap : (degreeBound D:ℚ)≤4*D := by rw [top];linarith
  have mreal : (((degreeBound D:ℚ)/4:ℚ):ℝ)≤(d:ℝ) := Rat.cast_le.mpr mid
  push_cast at mreal
  refine ⟨lo.trans (by unfold degreeBound;omega),by unfold degreeBound;omega,
    Nat.mul_le_mul_left 2 mono,mreal,by exact_mod_cast right,
    mreal.trans (by exact_mod_cast down),?_,by exact_mod_cast cap⟩
  rw [eq];exact_mod_cast cd

theorem usable_horizon (M N₀ : ℕ) (hM : 0<M) {γ : ℚ} (pos : 0<γ) (small : γ≤1/3)
    {B : ℚ} (base : 2≤B) (floorB : (N₀:ℚ)≤B) :
    ∃ (ρ : ℚ) (k : ℕ), ρ=1+γ/2^M ∧ 1<ρ ∧ 1<ρ^M ∧ ρ^M≤1+γ ∧ ∀ n : ℕ,
    let S := k*(1+Nat.log 2 n)+1
    let D := horizonDegree M S B ρ
    (n:ℚ)≤D 0 ∧ D (S-1)=B^M ∧
    (∀ i, i+1<S → D i=ρ^M*D (i+1) ∧ N₀≤degreeBound (D i) ∧
      0<D i ∧ 3*(D i:ℝ)/4≤(D (i+1):ℝ) ∧
      (degreeBound (D i):ℝ)/4≤(D (i+1):ℝ) ∧ (D (i+1):ℝ)≤degreeBound (D i) ∧
      (degreeBound (D i):ℝ)/4≤(D i:ℝ) ∧ 0<degreeBound (D (i+1)) ∧
      degreeBound (D (i+1))≤degreeBound (D i) ∧ (D (i+1):ℝ)≤((degreeBound (D (i+1))/2:ℕ):ℝ)) := by
  obtain ⟨hp,hpow,hclose⟩ := rational_ratio M hM pos (by linarith)
  let ρ := 1+γ/2^M
  obtain ⟨k,hk,reach⟩ := finite_horizon M hM (show 1≤B by linarith) hp
  refine ⟨ρ,k,rfl,hp,hpow,hclose,?_⟩
  intro n S D
  obtain ⟨init,last,step⟩ := reach n
  refine ⟨init,last,?_⟩
  intro i hi
  have low (t : ℕ) : B≤D t := by
    have x := one_le_pow₀ (le_of_lt hp) (n:=S-1-t)
    have l : B≤B*ρ^(S-1-t) := le_mul_of_one_le_right (by linarith) x
    have ge : 1≤B*ρ^(S-1-t) := (show 1≤B by linarith).trans l
    apply l.trans
    change B*ρ^(S-1-t) ≤ (B*ρ^(S-1-t))^M
    simpa only [pow_one] using pow_le_pow_right₀ ge hM
  have d2 := base.trans (low (i+1))
  have dp : 0<D (i+1) := by linarith
  have ex : D i=ρ^M*D (i+1) := step i hi
  have down : D (i+1)≤D i := ex ▸ le_mul_of_one_le_left dp.le hpow.le
  have cap : D i ≤ (4/3:ℚ)*D (i+1) := ex ▸ mul_le_mul_of_nonneg_right (hclose.trans (by linarith)) dp.le
  have close : 3*D i/4 ≤ D (i+1) := by linarith
  obtain ⟨floor,positive,mono,fourth,top,initfourth,cut,_⟩ :=
    rounding_step (floorB.trans (low (i+1))) d2 down close
  exact ⟨ex,floor.trans mono,dp.trans_le down,by exact_mod_cast close,fourth,top,initfourth,positive,mono,cut⟩

end MatchingPTAS.Concentration
