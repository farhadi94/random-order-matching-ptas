import MatchingPTAS.CausalFairStageBounds
import MatchingPTAS.ResourceSerialStageClose
/-! Every public comparison cut of an installed stage fits the same
quadratic-logarithmic register regime as the signed training values. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Resources.Serial
variable {W : ℕ} {τ : ℚ}

theorem limit_register {K} (g : Fin K→Geometry) (s M H Λ : ℕ) (data : GeometryData g s M)
    (positive : 0<Λ) (st : ∀j,(g j).stages≤H*Λ) (j : Fin K) (i : ℕ) :
    0≤(g j).limit i ∧ (g j).limit i≤((2^(s*(H+1)*M*Λ):ℕ):ℚ) := by
  let x:=data.base j
  let y:=data.ratio j
  let v:=x.powProd y ((g j).stages-i) (g j).exponent
  have val : (g j).degree i=v.val:= by rw [Geometry.degree,data.baseEq j,data.ratioEq j,ratio_geom_value]
  have z : 0≤v.val:= by unfold PositiveRatio.val;positivity
  have top : v.val≤(v.top:ℚ):=div_le_self (by positivity) (by exact_mod_cast v.positiveBot)
  have power:=ratio_geom_width x y ((g j).stages-i) (g j).exponent s (data.baseSize j) (data.ratioSize j)
  have count : (g j).stages-i+1≤(H+1)*Λ:=by nlinarith only [st j,positive,Nat.sub_le (g j).stages i]
  have ar:=Nat.mul_le_mul (Nat.mul_le_mul_left s count) (data.orderSize j)
  have upper : v.top≤2^(s*(H+1)*M*Λ):=power.1.trans (Nat.pow_le_pow_right (by decide) (ar.trans_eq (by ring)))
  have frac : 0≤(g j).fraction i ∧ (g j).fraction i≤1:=by
    change 0≤1/((g j).inverseRate i:ℚ) ∧ _≤1
    have nonzero : 0<(g j).inverseRate i:=by unfold Geometry.inverseRate Concentration.dyadicCutoff;positivity
    exact ⟨by positivity, (div_le_one (by exact_mod_cast nonzero)).mpr (by exact_mod_cast nonzero)⟩
  have m := mul_le_mul_of_nonneg_right frac.2 z
  simp only [Geometry.limit,val]
  exact ⟨div_nonneg (mul_nonneg frac.1 z) (by norm_num), (by nlinarith only [m,z] : (g j).fraction i*v.val/2≤v.val) |>.trans (top.trans (by exact_mod_cast upper))⟩

theorem TuningInput.limit_words (t : TuningInput W τ) (I : ℕ) :
    ∃L : ℕ,∀n h D d : ℕ,0<n→0<D→D<2^d→∀unit : Record n→ℕ,
    let a:=t.program I n scoreDen
    let w:=d+L*logBudget n h
    ∃cut : Fin a.K→ℕ→Word w,∀j i,((val (cut j i)):ℤ)=⌊(D:ℚ)*(a.code (cap:=t.capacity I n) unit).degreeLimit j i⌋ := by
  obtain ⟨s,M,H,geom⟩:=t.geometry_constants I scoreDen
  refine ⟨s*(H+1)*M,?_⟩
  intro n h D d hn pos fits unit a w
  obtain ⟨⟨data⟩,st⟩:=geom n h
  let code:=a.code (cap:=t.capacity I n) unit
  let raw (j : Fin a.K) (i : ℕ) := ⌊(D:ℚ)*code.degreeLimit j i⌋₊
  have both (j : Fin a.K) (i : ℕ):=limit_register a.spec s M H (logBudget n h) data (by exact Nat.succ_pos _) st (code.group j) i
  have rng (j : Fin a.K) (i : ℕ) : 0≤code.degreeLimit j i ∧ code.degreeLimit j i≤((2^(s*(H+1)*M*logBudget n h):ℕ):ℚ):=both j i
  refine ⟨fun j i=>fromNat w (raw j i),?_⟩
  intro j i
  obtain ⟨nonneg,upper⟩:=rng j i
  have bound : (D:ℚ)*code.degreeLimit j i<((2^w:ℕ):ℚ) := by
    have hi:=mul_le_mul_of_nonneg_left upper (by positivity : 0≤(D:ℚ))
    apply hi.trans_lt
    dsimp [w];rw [pow_add,Nat.cast_mul]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast fits) (by positivity)
  have small : raw j i<2^w:=(Nat.floor_lt (by positivity : 0≤(D:ℚ)*code.degreeLimit j i)).mpr bound
  rw [fromNat_val _ _ small]
  exact Int.natCast_floor_eq_floor (by positivity)

end MatchingPTAS.CausalCall
