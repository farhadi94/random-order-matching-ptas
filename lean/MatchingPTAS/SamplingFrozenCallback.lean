import MatchingPTAS.SamplingCallbackNeighborhood
import MatchingPTAS.ResourcePriceTest
import MatchingPTAS.ResourcePriceIsolate
import MatchingPTAS.SamplingOriginalCandidates
import MatchingPTAS.CausalCallCensor

/-! The rule used by acquisition is fixed by the earlier tags, weights
and random bits. A physical stage recovers it only on observed supports. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset Improvement LocalPatterns OuterCut PriceRound CausalCall Acquisition EligibilityStability
open scoped Classical
variable {n k b cap m u v : ℕ}

def frozenAnswer (r : TestRecipe k b) (w : Edge n→ℕ) (side : Fin n→Bool)
    (bits : List (Fin n→Bool)) (old : Finset (Edge n)) (v : Fin n) (S : Finset (Edge n)) : ℚ :=
  let fresh:=trim S r.newCutoff
  let M:=seedOutput (trim (old∩fresh) r.oldCutoff) w r.seedLimit ∅ bits
  let B:=select fresh (free M side) side
  let z:=Price.priceIterates B (fun e=>(w e:ℝ)) r.priceLimit ((r.step:ℝ)/r.common)
    ((r.reg:ℝ)/r.common) ((r.penalty:ℝ)/r.common) r.iterations
  if v∈free M side ∧ z v≤min (r.priceLimit:ℝ) ((((if side v then r.left else r.right):ℕ):ℝ)*(r.tau:ℝ)) then 1 else 0

theorem frozen_binary (r : TestRecipe k b) (w : Edge n→ℕ) (side : Fin n→Bool)
    (bits : List (Fin n→Bool)) (old : Finset (Edge n)) (v : Fin n) (S : Finset (Edge n)) :
    frozenAnswer r w side bits old v S=0 ∨ frozenAnswer r w side bits old v S=1 := by
  have bit (P : Prop) [Decidable P] : (if P then (1:ℚ) else 0)=0 ∨ (if P then (1:ℚ) else 0)=1 := by split <;> simp
  exact bit _

private theorem weights_local (B : Finset (Edge n)) (w u : Edge n→ℕ) (t : ℕ)
    (W step reg penalty : ℝ) (eqw : ∀e∈B,w e=u e) :
    Price.priceIterates B (fun e=>(w e:ℝ)) W step reg penalty t =
      Price.priceIterates B (fun e=>(u e:ℝ)) W step reg penalty t := by
  have ag (d : ℕ) (v : Fin n) : Price.agreeToDepth B B (fun e=>(w e:ℝ)) (fun e=>(u e:ℝ)) d v := by
    induction d generalizing v with
    | zero=>trivial
    | succ d ih=>exact ⟨rfl,fun e he=>congrArg (fun t:ℕ=>(t:ℝ)) (eqw e (mem_filter.mp he).1),ih _,fun _ _=>ih _⟩
  funext v;exact Price.priceIterates_local B B _ _ W step reg penalty t v (ag t v)

set_option maxHeartbeats 1700000 in
theorem recover_frozen (r : TestRecipe k b) (w : Edge n→ℕ) (old : Finset (Edge n)) (unit : Record n→ℕ)
    (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k) (box : Vector (Box (Record n) cap) k)
    (rows : List (Record n)) (v : Fin n) (S : Finset (Edge n)) (hp : 0<r.common)
    (marks : physicalOld r cs box rows (trim S r.newCutoff)=old∩trim S r.newCutoff)
    (weights : ∀e∈trim S r.newCutoff,retainedWeight (fun j : Fin k=>box[j.val]) unit e=w e) :
    (if priceAnswer r unit χ cs box rows v S then (1:ℚ) else 0)=
      frozenAnswer r w (markSide χ r.cut) (r.seedBits.map (markSide χ)) old v S := by
  let B:=trim S r.newCutoff
  let H:=trim (old∩B) r.oldCutoff
  let ws:=retainedWeight (fun j : Fin k=>box[j.val]) unit
  let side:=markSide χ r.cut
  let zs:=r.seedBits.map (markSide χ)
  have sub : H⊆B := (filter_subset ..).trans inter_subset_right
  have seed:=seed_weights_on H ws w r.seedLimit zs (fun e he=>weights e (sub he))
  let M:=seedOutput H w r.seedLimit ∅ zs
  let K:=select B (free M side) side
  have prices:=weights_local K ws w r.iterations r.priceLimit ((r.step:ℝ)/r.common) ((r.reg:ℝ)/r.common) ((r.penalty:ℝ)/r.common)
    (fun e he=>weights e (mem_filter.mp he).1)
  have spec:=priceAnswer_spec r unit χ cs box rows v S hp
  dsimp only at spec
  rw [marks] at spec
  change priceAnswer r unit χ cs box rows v S=true ↔ v∈free (seedOutput H ws r.seedLimit ∅ zs) side ∧ _ at spec
  rw [seed] at spec
  change priceAnswer r unit χ cs box rows v S=true ↔ v∈free M side ∧ Price.priceIterates K (fun e=>(ws e:ℝ)) _ _ _ _ _ v≤_ at spec
  rw [prices] at spec
  unfold frozenAnswer
  exact if_congr spec rfl rfl

theorem frozen_isolate (r : TestRecipe k b) (w : Edge n→ℕ) (old : Finset (Edge n)) (unit : Record n→ℕ)
    (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k) (box : Vector (Box (Record n) cap) k)
    (hp : 0<r.common) (ht : 0≤r.tau) (v : Fin n) :
    frozenAnswer r w (markSide χ r.cut) (r.seedBits.map (markSide χ)) old v ∅=1 := by
  have none : trim (∅:Finset (Edge n)) r.newCutoff=∅ := filter_empty _
  have none' : physicalOld r cs box [] (∅:Finset (Edge n))=∅ := eq_empty_iff_forall_notMem.mpr
    (fun e he=>notMem_empty e (physicalOld_subset r cs box [] _ he))
  have h:=recover_frozen r w old unit χ cs box [] v ∅ hp (by rw [none,none',inter_empty]) (by simp [none])
  rw [priceAnswer_isolate r unit χ cs box [] ∅ v (by simp) ht] at h
  simpa using h.symm

theorem physical_old_restrict (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k)
    (box : Vector (Box (Record n) cap) k) (rows : List (Record n)) {A B : Finset (Edge n)} (sub : A⊆B) :
    physicalOld r cs box rows A=A∩physicalOld r cs box rows B := by
  ext e
  by_cases ha : e∈A
  · simp only [mem_inter,ha,true_and]
    have h : e∈A ↔ e∈B := iff_of_true ha (sub ha)
    simp only [physicalOld,clear,mem_filter,mem_image,earlier,cutoffRecords,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    apply and_congr_left'
    constructor <;> rintro ⟨x,⟨⟨row,member⟩,tag⟩,rfl⟩
    · exact ⟨x,⟨⟨row,h.mp member⟩,tag⟩,rfl⟩
    · exact ⟨x,⟨⟨row,h.mpr member⟩,tag⟩,rfl⟩
  · have no : e∉physicalOld r cs box rows A := fun he=>ha (physicalOld_subset r cs box rows A he)
    simp [ha,no]

end MatchingPTAS.Resources
