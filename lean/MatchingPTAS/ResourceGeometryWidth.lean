import MatchingPTAS.ResourceGeometricCopy
import MatchingPTAS.ResourceCumulative

/-! # Width of geometric increments, quota denominators, and frozen probabilities -/
namespace MatchingPTAS.Resources
open Concentration

structure PositiveRatio where
  top : ℕ
  bot : ℕ
  positiveTop : 0<top
  positiveBot : 0<bot

def PositiveRatio.val (x : PositiveRatio) : ℚ := x.top / (x.bot : ℚ)
def PositiveRatio.small (x : PositiveRatio) (w : ℕ) := x.top≤2^w ∧ x.bot≤2^w

def PositiveRatio.powProd (x y : PositiveRatio) (j M : ℕ) : PositiveRatio :=
  ⟨(x.top*y.top^j)^M,(x.bot*y.bot^j)^M,by have:=x.positiveTop;have:=y.positiveTop;positivity,
    by have:=x.positiveBot;have:=y.positiveBot;positivity⟩

theorem ratio_geom_value (x y : PositiveRatio) (j M : ℕ) :
    (x.powProd y j M).val=(x.val*y.val^j)^M := by
  simp only [PositiveRatio.val,PositiveRatio.powProd,Nat.cast_pow,Nat.cast_mul,div_pow,div_mul_div_comm]

theorem ratio_geom_width (x y : PositiveRatio) (j M c : ℕ) (h : x.small c) (t : y.small c) :
    (x.powProd y j M).small (c*(j+1)*M) := by
  have arm (a b : ℕ) (ha : a≤2^c) (hb : b≤2^c) : (a*b^j)^M≤2^(c*(j+1)*M) := by
    have hi:=Nat.pow_le_pow_left (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb j)) M
    apply hi.trans_eq
    rw [←pow_mul,←pow_add,←pow_mul];congr 1;ring
  exact ⟨arm x.top y.top h.1 t.1,arm x.bot y.bot h.2 t.2⟩

def PositiveRatio.quot (x y : PositiveRatio) : PositiveRatio :=
  ⟨x.top*y.bot,x.bot*y.top,Nat.mul_pos x.positiveTop y.positiveBot,Nat.mul_pos x.positiveBot y.positiveTop⟩

theorem div_value (x y : PositiveRatio) : (x.quot y).val=x.val/y.val := by
  have d0 : (x.bot:ℚ)≠0 := Nat.cast_ne_zero.mpr x.positiveBot.ne'
  have d1 : (y.top:ℚ)≠0 := Nat.cast_ne_zero.mpr y.positiveTop.ne'
  have d2 : (y.bot:ℚ)≠0 := Nat.cast_ne_zero.mpr y.positiveBot.ne'
  simp only [PositiveRatio.val,PositiveRatio.quot,Nat.cast_mul];field_simp

theorem div_width (x y : PositiveRatio) (a b : ℕ) (hx : x.small a) (hy : y.small b) :
    (x.quot y).small (a+b) := by
  rw [PositiveRatio.small,pow_add]
  exact ⟨Nat.mul_le_mul hx.1 hy.2,Nat.mul_le_mul hx.2 hy.1⟩

def PositiveRatio.signed (x : PositiveRatio) : SignedFraction := ⟨x.top,x.bot,x.positiveBot⟩

theorem canonical_ratio (x : PositiveRatio) {L} (small : x.small L) :
    x.val.num.natAbs≤2^L ∧ x.val.den≤2^L := by
  obtain ⟨num,den⟩:=canonical_width x.signed
  have same : x.signed.val=x.val := by simp [PositiveRatio.signed,SignedFraction.val,PositiveRatio.val]
  rw [same] at num den
  exact ⟨num.trans (by simpa [PositiveRatio.signed] using small.1),den.trans small.2⟩

/-- The representation comes from the numerator and denominator of each
fixed epsilon-dependent ratio. None of them depends on n or stream order. -/
theorem geometry_registers (g : Geometry) (x y z : PositiveRatio) (c : ℕ)
    (xb : g.base=x.val) (yr : g.ratio=y.val) (zs : g.sizeNumerator=z.val)
    (large : 0<g.exponent) (xw : x.small c) (yw : y.small c) (zw : z.small c) (i : ℕ) :
    let L := c*(g.stages+1)*g.exponent
    let inc:=z.quot (x.powProd y (g.stages-i) g.exponent)
    g.size i=inc.val ∧ inc.small (c+L) ∧
      1≤g.inverseRate i ∧ g.inverseRate i≤2^(L+1) := by
  intro L inc
  let v := x.powProd y (g.stages-i) g.exponent
  have d : g.degree i=v.val := by rw [Geometry.degree,xb,yr,ratio_geom_value]
  have le := ratio_geom_width x y (g.stages-i) g.exponent c xw yw
  have expLe : c*((g.stages-i)+1)*g.exponent≤L := by
    apply Nat.mul_le_mul_right;apply Nat.mul_le_mul_left;omega
  have valSmall : v.small L := ⟨le.1.trans (Nat.pow_le_pow_right (by decide) expLe),
    le.2.trans (Nat.pow_le_pow_right (by decide) expLe)⟩
  have single : v.val≤(v.top:ℚ) := by
    apply div_le_self (by positivity)
    exact_mod_cast v.positiveBot
  have dp : 0<g.degree i := by rw [d];unfold PositiveRatio.val;have:=v.positiveTop;have:=v.positiveBot;positivity
  have ceilPos : 0<⌈g.degree i⌉₊ := Nat.ceil_pos.mpr dp
  have cutoff := (dyadic_bracket large (show 0<2*⌈g.degree i⌉₊ by omega)).1
  have upper : ⌈g.degree i⌉₊≤v.top := Nat.ceil_le.mpr (d ▸ single)
  have cutPos : 0<g.inverseRate i := by unfold Geometry.inverseRate dyadicCutoff;positivity
  have co : g.inverseRate i≤(g.inverseRate i)^g.exponent := by
    simpa using Nat.pow_le_pow_right cutPos (show 1≤g.exponent from large)
  refine ⟨by rw [Geometry.size,d,zs,div_value],div_width _ _ _ _ zw valSmall,cutPos,?_⟩
  have a:=co.trans cutoff
  rw [pow_succ]
  nlinarith [valSmall.1]

/-- Every denominator of a prefix sum used by a frozen suffix rule fits
quadratically many logarithmic bits. Works simultaneously for all cutoffs. -/
theorem prefix_probability_width (g : Geometry) (u : ℕ→PositiveRatio) (j maxStages L C H : ℕ)
    (posL : 0<L) (hj : j≤maxStages) (bound : maxStages≤H*L)
    (rep : ∀i<j,g.size i=(u i).val) (bits : ∀i<j,(u i).small (C*L)) :
    (g.prefix j).num.natAbs<2^((C*H+H+1)*L^2) ∧ (g.prefix j).den<2^((C*H+H+1)*L^2) := by
  let xs:=(List.range j).map (fun i=>(u i).signed)
  have len : xs.length≤H*L := by simpa [xs] using hj.trans bound
  have fits (z : SignedFraction) (h : z∈xs) : |z.num|≤(2:ℤ)^(C*L) ∧ z.den≤2^(C*L) := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
    have b:=bits i (List.mem_range.mp hi)
    refine ⟨?_,b.2⟩
    simp only [PositiveRatio.signed,abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast b.1
  have limit:=canonical_cumulative xs H L C posL len fits
  have eq : (xs.map SignedFraction.val).sum=g.prefix j := by
    have rangeSum (f : ℕ→ℚ) (k : ℕ) : ((List.range k).map f).sum=∑i∈Finset.range k,f i := by
      induction k with
      | zero=>simp
      | succ k ih=>simp only [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
          List.sum_singleton,Finset.sum_range_succ,ih]
    simp only [xs,List.map_map,Geometry.prefix,rangeSum]
    apply Finset.sum_congr rfl;intro i hi
    simpa [Function.comp_def,PositiveRatio.signed,SignedFraction.val,PositiveRatio.val] using (rep i (Finset.mem_range.mp hi)).symm
  rwa [eq] at limit

end MatchingPTAS.Resources
