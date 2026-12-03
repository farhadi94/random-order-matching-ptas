import MatchingPTAS.CausalKnownSpace
import MatchingPTAS.CausalMixedResources
import MatchingPTAS.ResourceOuterColors

/-! Bounded-retry fair-bit simulation of the fixed program, including
its actual seed and cut rows. The event may be any predicate of the final
matching. A retry abort costs at most the separately allocated probability. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources

def ProgramRecipe.bitTree {O I W n cap : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ)
    (width : ℕ) (unit : Record n→ℕ) (xs : List (Record n)) :=
  physicalTree (a.code (cap:=cap) unit) (frameGuard width)
    (packedColorTree n a.seedTime (outerRowSlots a.seedTime)) a.schedule xs

theorem TuningInput.configured_coins {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I Q : ℕ) :
    ∃s M H A : ℕ,∀{n : ℕ},0<n → ∀ (h slack : ℕ) (xs : List (Record n)),xs.length≤n^2 →
    ∀(unit : Record n→ℕ) (event : Finset (Edge n)→Bool),
      let a:=t.program I n scoreDen
      let Λ:=logBudget n h
      let cap:=t.capacity I n
      let width:=Q*Λ^2
      let machine:=a.run (cap:=cap) xs.length width unit
      let tree:=a.bitTree (cap:=cap) width unit xs
      let steps:=treeBudget xs.length a.schedule.length a.K cap (a.B*n)
      let attempts:=retryExponent a.K A H 0 a.B Λ+slack
      tree.worstBits attempts≤steps*(attempts*geometricWord s M H Λ) ∧
        ((((machine.read machine.start xs).bind machine.finish).map event) true).toReal-(1/2:ℝ)^slack≤
          tree.cappedMean attempts (fun out=>if event out then 1 else 0) := by
  obtain ⟨s,M,H,geometry⟩:=t.geometry_constants I scoreDen
  let A:=t.capacityFactor I+1+Q
  refine ⟨s,M,H,A,?_⟩
  intro n hn h slack xs lim unit event a Λ cap width machine tree steps attempts
  obtain ⟨⟨data⟩,stages⟩:=geometry n h
  have pos : 0<Λ := Nat.succ_pos _
  have ids : n≤2^Λ := Nat.le_of_lt <| (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [Λ,logBudget];omega))
  have size : cap≤A*n*Λ^0 := by
    rw [pow_zero,mul_one];exact (t.capacity_linear I n hn).trans (Nat.mul_le_mul_right n (by dsimp [A];omega))
  have num : width≤A*Λ^2 := Nat.mul_le_mul_right _ (by dsimp [A];omega)
  let code:=configured (priceSlots W τ) (a.baseCode (cap:=cap) unit) a.edgeTest
  let kernels:=fun (j : Fin a.K)=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2
  let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
  have wid : 0<geometricWord s M H Λ := by unfold geometricWord;positivity
  have budgets:=(mixed_resources (B:=0) xs width I (priceSlots W τ) code a.spec kernels a.recipes unit
    A 0 H Λ s M slack data stages hn pos ids (by omega) size num colors
    (packed_color_width n _ a.seedTime _ wid) event).2
  refine ⟨budgets.1,?_⟩
  have reward:=budgets.2
  have equal : colors.law=physicalColors n a.seedTime:=packed_color_law ..
  let copy:=fun colorsLaw=>knownCopy (a.code (cap:=cap) unit) colorsLaw (frameGuard width) (drawPlan xs.length a.schedule)
  let value:=fun colorLaw=>((((copy colorLaw).read (copy colorLaw).start xs).bind (copy colorLaw).finish).map event) true
  change (value colors.law).toReal-(1/2:ℝ)^slack≤_ at reward
  rw [equal] at reward
  exact reward

end MatchingPTAS.CausalCall
