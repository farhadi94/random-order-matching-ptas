import MatchingPTAS.CausalTunedDuration
import MatchingPTAS.SamplingCallConfidence
import MatchingPTAS.ResourceFinalBounds

/-! Uniform public geometric encoding for the indexed controller. Only the
stage count can change when the number of vertices changes. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset

def PositiveRatio.fromRat (q : ℚ) (h : 0<q) : PositiveRatio :=
  ⟨q.num.toNat,q.den,by have v:=Rat.num_pos.mpr h;omega,q.den_pos⟩

theorem PositiveRatio.fromRat_val (q : ℚ) (h : 0<q) : (PositiveRatio.fromRat q h).val=q := by
  unfold PositiveRatio.fromRat PositiveRatio.val
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_pos.mpr h).le,Rat.num_div_den]

theorem public_data {k : ℕ} (g : Fin k→Geometry)
    (pos : ∀j,0<(g j).base ∧ 0<(g j).ratio ∧ 0<(g j).sizeNumerator ∧ 0<(g j).exponent) :
    ∃s M,Nonempty (GeometryData g s M) := by
  let base:=fun j=>PositiveRatio.fromRat (g j).base (pos j).1
  let ratio:=fun j=>PositiveRatio.fromRat (g j).ratio (pos j).2.1
  let num:=fun j=>PositiveRatio.fromRat (g j).sizeNumerator (pos j).2.2.1
  let mag:=fun j=>(base j).top+(base j).bot+(ratio j).top+(ratio j).bot+(num j).top+(num j).bot+(g j).initial.den
  let s:=univ.sup mag
  let M:=univ.sup (fun j=>(g j).exponent)
  have size (j) : mag j≤2^s := (le_sup (f:=mag) (mem_univ j)).trans (Nat.lt_two_pow_self.le)
  refine ⟨s,M,⟨⟨base,ratio,num,fun j=>(PositiveRatio.fromRat_val ..).symm,
    fun j=>(PositiveRatio.fromRat_val ..).symm,fun j=>(PositiveRatio.fromRat_val ..).symm,?_,?_,?_,?_,
    fun j=>(pos j).2.2.2,fun j=>le_sup (f:=fun j=>(g j).exponent) (mem_univ j)⟩⟩⟩
  all_goals intro j;have x:=size j;dsimp only [mag] at x
  all_goals first | exact ⟨by omega,by omega⟩ | omega

theorem GeometryData.transfer {k s M : ℕ} {a b : Fin k→Geometry} (h : GeometryData a s M)
    (eq : ∀j,(b j).base=(a j).base ∧ (b j).ratio=(a j).ratio ∧
      (b j).sizeNumerator=(a j).sizeNumerator ∧ (b j).initial=(a j).initial ∧ (b j).exponent=(a j).exponent) :
    Nonempty (GeometryData b s M) := by
  refine ⟨⟨h.base,h.ratio,h.numerator,fun j=>(eq j).1.trans (h.baseEq j),
    fun j=>(eq j).2.1.trans (h.ratioEq j),fun j=>(eq j).2.2.1.trans (h.numeratorEq j),
    h.baseSize,h.ratioSize,h.numeratorSize,?_,?_,?_⟩⟩
  · intro j;rw [(eq j).2.2.2.1];exact h.initialSize j
  · intro j;rw [(eq j).2.2.2.2];exact h.orderPos j
  · intro j;rw [(eq j).2.2.2.2];exact h.orderSize j

end MatchingPTAS.Resources

namespace MatchingPTAS.CausalCall
open Finset Resources Acquisition OuterCut
variable {W : ℕ} {τ : ℚ} (t : TuningInput W τ)

theorem TuningInput.geometry_constants (I : ℕ) (den : Polynomial ℚ→ℕ→ℕ) :
    ∃s M H : ℕ,∀n h,Nonempty (GeometryData (t.program I n den).spec s M) ∧
      ∀j,((t.program I n den).spec j).stages≤H*logBudget n h := by
  let idx:=Fin (numSlots (outerRounds t.gain) I W τ)
  let parts:=fun (j : idx)=>t.innerAt I (coords j).1 ((coords j).2.1.val-1)
  have good (j : idx) := (inner_valid t.weight (τ:ℝ) t.time t.grid t.duration t.priceTime t.tolerance t.tolPos
    (t.outerAt I (coords j).1) (t.innerFactor I (coords j).1 ((coords j).2.1.val-1))).2.2.2.2
  let spec:=fun (n : ℕ) (j : idx)=>(t.program I n den).spec j
  have shownSpec (n : ℕ) (j : idx) : spec n j=
    if (coords j).2.1.val=0 then ⟨0,1,2,2,1,(t.outerAt I (coords j).1).rate⟩ else
    (parts j).design.physicalGeometry n (parts j).rate := rfl
  have positive (j : idx) : 0<(spec 0 j).base ∧ 0<(spec 0 j).ratio ∧ 0<(spec 0 j).sizeNumerator ∧ 0<(spec 0 j).exponent := by
    rw [shownSpec];split
    · norm_num
    · exact ⟨(by norm_num : (0:ℚ)<2).trans_le (good j).base,zero_lt_one.trans (good j).rho,(good j).amount,(good j).exponent⟩
  obtain ⟨s,M,⟨data⟩⟩:=public_data (spec 0) positive
  let coeff:=fun j=>(Design.log_stages (parts j).design).choose
  let H:=univ.sup coeff
  refine ⟨s,M,H,?_⟩
  intro n h
  constructor
  · apply data.transfer (b:=spec n)
    intro j
    rw [shownSpec,shownSpec]
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · intro j
    change (spec n j).stages≤_
    rw [shownSpec];split
    · exact Nat.zero_le _
    · exact ((Design.log_stages (parts j).design).choose_spec n h).trans
        (Nat.mul_le_mul_right _ (le_sup (f:=coeff) (mem_univ j)))

end MatchingPTAS.CausalCall
