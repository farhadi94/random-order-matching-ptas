import MatchingPTAS.CausalStaticTickets
import MatchingPTAS.CausalCallCalibration
import MatchingPTAS.QuotaSequence

/-! The physical window-subset law can be sampled on a single, fixed
coordinate universe of original labels. This also supplies independent
dummy digits for labels which have already arrived. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration EndpointSample
open scoped Classical NNReal
variable {m : ℕ} {A : Type} [DecidableEq A]

def markedSubset (ids : A→Fin m) (S : Finset A) (z : Fin m→Bool) :=
  S.filter (fun x=>z (ids x))

theorem subset_atom (μ : PMF Bool) (p : ℝ) (yes : (μ true).toReal=p) (no : (μ false).toReal=1-p)
    (ids : A→Fin m) (S U : Finset A) (inj : Set.InjOn ids S) (sub : U⊆S) :
    productMean (fun _ : Fin m=>μ) (fun z=>if markedSubset ids S z=U then (1:ℝ) else 0)=markMass p S U := by
  let Y:=U.image ids
  let N:=(S \ U).image ids
  have disj : Disjoint Y N:=by
    rw [disjoint_left];intro i hi hn
    obtain ⟨u,hu,eu⟩:=mem_image.mp hi
    obtain ⟨z,hz,ez⟩:=mem_image.mp hn
    obtain ⟨hs,hn⟩:=mem_sdiff.mp hz
    exact hn (inj hs (sub hu) (ez.trans eu.symm) ▸ hu)
  let matchBit (i : Fin m) (b : Bool) : Prop :=
    (i∈Y → b=true) ∧ (i∈N → b=false)
  have sets (z) : markedSubset ids S z=U ↔ ∀i,matchBit i (z i) := by
    constructor
    · intro eq i
      constructor
      · rintro hit;obtain ⟨x,hx,rfl⟩:=mem_image.mp hit
        have selected : x∈markedSubset ids S z:=eq.symm ▸ hx
        exact (mem_filter.mp selected).2
      · rintro hit;obtain ⟨x,hx,rfl⟩:=mem_image.mp hit
        have ⟨on,off⟩:=mem_sdiff.mp hx
        cases b : z (ids x) with
        | false=>rfl
        | true=>exact False.elim (off (eq ▸ (mem_filter.mpr ⟨on,b⟩:x∈markedSubset ids S z)))
    · intro bits;ext x
      by_cases on : x∈U
      · simp [markedSubset,sub on,on,(bits (ids x)).1 (mem_image_of_mem ids on)]
      · constructor
        · intro hx;obtain ⟨hs,bit⟩:=mem_filter.mp hx
          have f:=(bits (ids x)).2 (mem_image_of_mem ids (mem_sdiff.mpr ⟨hs,on⟩))
          simp [f] at bit
        · exact fun h=>False.elim (on h)
  let term (i : Fin m) (b : Bool) : ℝ:=if matchBit i b then 1 else 0
  have point (z) : (if markedSubset ids S z=U then (1:ℝ) else 0)=∏i,term i (z i) := by
    rw [show (∏i,term i (z i))=if ∀i,matchBit i (z i) then 1 else 0 from by
      have h:=Fintype.prod_boole (M₀:=ℝ) (p:=fun i=>matchBit i (z i))
      by_cases all : ∀i,matchBit i (z i) <;> simpa only [term,all,↓reduceIte] using h]
    exact if_congr (sets z) rfl rfl
  simp_rw [point]
  rw [product_test]
  have single (i) : oneMean μ (term i)=(if i∈Y then p else 1)*(if i∈N then 1-p else 1) := by
    by_cases good : i∈Y
    · have bad : i∉N:=fun h=>disjoint_left.mp disj good h
      simp [oneMean,term,matchBit,good,bad,yes]
    · by_cases bad : i∈N <;> simp [oneMean,term,matchBit,good,bad,yes,no]
  simp_rw [single]
  rw [prod_mul_distrib,←prod_filter,←prod_filter]
  have sizeY : Y.card=U.card:=card_image_of_injOn (inj.mono sub)
  have sizeN : N.card=S.card-U.card:=(card_image_of_injOn (inj.mono (sdiff_subset : S \ U⊆S))).trans (card_sdiff_of_subset sub)
  simp [sizeY,sizeN,markMass]

theorem subset_pay (μ : PMF Bool) (p : ℝ) (yes : (μ true).toReal=p) (no : (μ false).toReal=1-p)
    (ids : A→Fin m) (S : Finset A) (inj : Set.InjOn ids S) (F : Finset A→ℝ) :
    productMean (fun _ : Fin m=>μ) (fun z=>F (markedSubset ids S z))=
      ∑U∈S.powerset,markMass p S U*F U := by
  let term (U : ↥S.powerset) (z : Fin m→Bool) : ℝ:=
    F U.val*(if markedSubset ids S z=U.val then 1 else 0)
  have expan (z) : F (markedSubset ids S z)=∑U,term U z := by
    let sel : ↥S.powerset:=⟨markedSubset ids S z,mem_powerset.mpr (filter_subset _ _)⟩
    rw [Fintype.sum_eq_single sel (fun U ne=>by simp [term,show markedSubset ids S z≠U.val from fun eq=>ne (Subtype.ext eq.symm)])]
    simp [sel,term]
  simp_rw [expan]
  rw [product_sum]
  change (∑U : ↥S.powerset,productMean _ (fun z=>F U.val*(if markedSubset ids S z=U.val then 1 else 0)))=_
  simp_rw [product_scale]
  rw [←Finset.sum_coe_sort S.powerset (fun U=>markMass p S U*F U)]
  apply sum_congr rfl
  intro U _
  rw [subset_atom μ p yes no ids S U.val inj (mem_powerset.mp U.property),mul_comm]

end MatchingPTAS.CausalCall
