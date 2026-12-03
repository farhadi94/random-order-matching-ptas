import MatchingPTAS.SamplingFrozenCallback

/-! The static acquisition rule and the exact numbered-test target. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources LocalPatterns PriceRound EligibilityStability Acquisition
open scoped Classical
variable {n k m u v b cap W : ℕ}

theorem series_fresh (e : Labels n m u v) (z : Fin u→Bool) (s : InnerSeries n k cap W) (hp : 0<W) (i : ℕ)
    (marker : univ.image e.marker=s.K i) (dates : hits e.marker z=s.sample i) :
    trim (e.H z) (s.degree i)=(s.data hp i).K₀ := by
  change trim (EndpointSample.remaining e.marker z) (s.degree i)=clear (removed (s.K i) (s.sample i) (s.degree i)) (s.K i)
  rw [←after_hits,marker,dates,fresh_trim_eq]

set_option maxHeartbeats 1400000 in
theorem numbered_mask (e : Labels n m u v) (z : Fin u→Bool) (s : InnerSeries n k cap W)
    (hW : 0<W) (τ : ℚ) (hτ : 0<τ) (steps : ℕ→ℕ) (i : ℕ) (p : Test W (τ:ℝ)) (base : TestRecipe k b)
    (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k) (boxes : Vector (Box (Record n) cap) k) (unit : Record n→ℕ)
    (rows : List (Record n)) (side : markSide χ base.cut=s.side) (tapes : base.seedBits.map (markSide χ)=s.zs)
    (dold : base.oldCutoff=s.d) (long : base.seedLimit=s.L) (lbin : base.left=p.1.val) (rbin : base.right=p.2.val)
    (marker : univ.image e.marker=s.K i) (dates : hits e.marker z=s.sample i)
    (old : physicalOld base cs boxes rows (s.data hW i).K₀=clear s.X (s.H∩(s.data hW i).K₀))
    (weight : ∀f∈(s.data hW i).K₀,retainedWeight (fun j : Fin k=>boxes[j.val]) unit f=s.w f) :
    let r:=installGrid base W (s.degree i) τ (steps (s.degree i))
    e.F (acquisitionRadius r) (s.degree i) z (frozenAnswer r s.w s.side s.zs (clear s.X s.H))=
      boolSet (vertexTest (s.data hW i) (τ:ℝ) p (testPrices s hW (τ:ℝ) steps i)) := by
  intro r
  have fresh:=series_fresh e z s hW i marker dates
  have old' : physicalOld r cs boxes rows (s.data hW i).K₀=clear s.X (s.H∩(s.data hW i).K₀) := old
  have pos : 0<r.common := (installed_grid base W (s.degree i) τ (steps (s.degree i)) hW hτ).1
  ext x
  simp only [Labels.F,boolSet,mem_filter,mem_univ,true_and]
  let V:=view (trim (e.H z) (s.degree i)) x (acquisitionRadius r)
  have sub : V⊆(s.data hW i).K₀ := fresh ▸ (show V⊆trim (e.H z) (s.degree i) from filter_subset ..)
  have cut : trim V r.newCutoff⊆(s.data hW i).K₀ := (filter_subset ..).trans sub
  have tags : physicalOld r cs boxes rows (trim V r.newCutoff)=clear s.X s.H∩trim V r.newCutoff := by
    rw [physical_old_restrict r cs boxes rows cut,old']
    ext f
    simp only [clear,mem_inter,mem_filter]
    have inc:=@cut f
    tauto
  have recovered:=recover_frozen r s.w (clear s.X s.H) unit χ cs boxes rows x V pos tags (fun f hf=>weight f (cut hf))
  have sameSide : markSide χ r.cut=s.side := side
  have sameBits : r.seedBits.map (markSide χ)=s.zs := tapes
  rw [sameSide,sameBits] at recovered
  have viewRoot : priceAnswer r unit χ cs boxes rows x V=priceAnswer r unit χ cs boxes rows x (e.H z) :=
    priceAnswer_core_view r unit χ cs boxes rows (e.H z) x pos
  have full := series_callback s hW τ hτ steps i p base χ cs boxes unit rows (e.H z) x side tapes dold long lbin rbin fresh (fresh.symm ▸ old) weight
  change ((frozenAnswer r s.w s.side s.zs (clear s.X s.H) x V:ℚ):ℝ)=1 ↔ _
  rw [←recovered,viewRoot,full]
  split <;> simp_all

end MatchingPTAS.CausalCall
