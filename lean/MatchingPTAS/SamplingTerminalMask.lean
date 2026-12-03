import MatchingPTAS.SamplingSeriesMask
import MatchingPTAS.ResourceBankEOF

/-! Earlier marked records and weights in the final series give the
reference equality used in the numbered test. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources LocalPatterns PriceRound EligibilityStability Acquisition UnknownLength
open scoped Classical
variable {n k m u v b cap W : ℕ}

theorem full_old_tags (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k)
    (box : Vector (Box (Record n) cap) k) (S : Finset (Edge n)) :
    physicalOld r cs box (sourceRows box) S=clear cs[r.oldCensor.val] (prefixGraph box r.oldStart∩S) := by
  rw [physicalOld,earlier_eq]
  ext e
  simp only [clear,mem_filter]
  apply and_congr_left'
  simp only [markedEarlier,prefixGraph,maskRows,edgeSet,cutoffRecords,mem_image,mem_filter,mem_inter,
     List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨⟨row,inside⟩,mark⟩,rfl⟩;exact ⟨⟨x,⟨row,mark⟩,rfl⟩,inside⟩
  · rintro ⟨⟨x,⟨row,mark⟩,rfl⟩,inside⟩;exact ⟨x,⟨⟨row,inside⟩,mark⟩,rfl⟩

theorem terminal_numbered_mask (e : Labels n m u v) (z : Fin u→Bool) (s : InnerSeries n k cap W)
    (hW : 0<W) (τ : ℚ) (hτ : 0<τ) (steps : ℕ→ℕ) (i : ℕ) (p : Test W (τ:ℝ)) (base : TestRecipe k b)
    (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k) (unit : Record n→ℕ)
    (side : markSide χ base.cut=s.side) (tapes : base.seedBits.map (markSide χ)=s.zs)
    (dold : base.oldCutoff=s.d) (long : base.seedLimit=s.L) (lbin : base.left=p.1.val) (rbin : base.right=p.2.val)
    (marker : univ.image e.marker=s.K i) (dates : hits e.marker z=s.sample i)
    (start : base.oldStart=s.start) (oldCensor : cs[base.oldCensor.val]=s.X)
    (original : ∀x∈retained (bankOf s.boxes),unit x=s.w x.edge) :
    let r:=installGrid base W (s.degree i) τ (steps (s.degree i))
    e.F (acquisitionRadius r) (s.degree i) z (frozenAnswer r s.w s.side s.zs (clear s.X s.H))=
      boolSet (vertexTest (s.data hW i) (τ:ℝ) p (testPrices s hW (τ:ℝ) steps i)) := by
  apply numbered_mask e z s hW τ hτ steps i p base χ cs s.boxes unit (sourceRows s.boxes) side tapes dold long lbin rbin marker dates
  · rw [full_old_tags,start,oldCensor]
    rfl
  · intro f hf
    exact retainedWeight_consistent (bankOf s.boxes) unit s.w original ((prefix_kept s.boxes (s.offset i)) ((s.data hW i).view_sub hf))

end MatchingPTAS.CausalCall
