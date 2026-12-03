import MatchingPTAS.SamplingObservedKernel
import MatchingPTAS.ResourceBankEOF

/-! The marked, physically stored reference rows certify every synthetic
subset inspected by the integer stage scorer on that same prefix. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset CausalCall UnknownLength LocalPatterns PriceRound Improvement Concentration
open scoped Classical
variable {n k b cap : ℕ}

set_option maxHeartbeats 900000 in
theorem score_after_reference (r : TestRecipe k b) (G : GraphInput n) (w : Edge n→ℕ) (units : Record n→ℕ)
    (oldBox : Vector (Box (Record n) cap) k) (votes : Record n→Vector Bool k) (d : ℕ)
    (prior tail rows : List (Record n)) (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k)
    (hp : 0<r.common) (P : Polynomial ℚ) (K : ℕ) (v : Fin n)
    (fitsOld : fits (votesOf votes) (bankOf oldBox) prior)
    (fresh : ∀x∈prior,x∉sourceRows oldBox) (later : ∀x∈tail,x∉sourceRows oldBox ∧ x∉prior)
    (old : ∀x∈sourceRows oldBox,x∈G.records) (input : ∀x∈prior++tail,x∈G.records)
    (unitsOn : ∀x∈G.records,units x=w x.edge)
    (sample : rows.toFinset ⊆ (maskRows oldBox (fun mask _=>beforeHit d mask)).toFinset ∪
      prior.toFinset.filter (fun x=>beforeHit d (votes x))) :
    let prev:=clear cs[r.oldCensor.val] (edgeSet (tagged oldBox votes r.oldStart (prior++tail).toFinset))
    let box:=CausalCall.advance oldBox votes prior
    let H:=(rows.map Record.edge).toFinset
    ∀S⊆H,rootedSquare P (acquisitionRadius r) K
      (frozenAnswer r w (markSide χ r.cut) (r.seedBits.map (markSide χ)) prev) v S=
      rawScore P (fun Q=>if priceAnswer r units χ cs box rows v Q then 1 else 0) K S^2 := by
  intro prev box H
  have records : cutoffRecords H rows=rows.toFinset := by
    ext x
    simp only [cutoffRecords,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.left,fun hx=>⟨hx,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩⟩
  have edges : edgeSet rows.toFinset=H := by ext;simp [edgeSet,H]
  have marks:=physicalOld_correct r G oldBox votes d prior tail rows H cs fitsOld fresh later old input (records ▸ sample)
  have tag : physicalOld r cs box rows H=prev∩H := by
    rw [records,edges] at marks
    apply marks.trans
    ext e;simp only [clear,mem_inter,mem_filter,prev];tauto
  have inside : ∀x∈rows,x∈sourceRows box := by
    have grp:=exact_mask_prefix oldBox votes prior fitsOld fresh (fun mask _=>beforeHit d mask)
      (fun x h=>by obtain ⟨i,_,yes⟩:=(before_iff _ _).mp h;exact ⟨i,yes⟩)
    rw [←grp] at sample
    exact fun x hx=>(List.mem_filter.mp (List.mem_toFinset.mp (sample (List.mem_toFinset.mpr hx)))).1
  have wt (e) (he : e∈H) : retainedWeight (bankOf box) units e=w e := by
    apply retainedWeight_consistent (bankOf box) units w
    · intro x hx
      obtain ⟨j,hj⟩:=(retained_mem _ _).mp (List.mem_toFinset.mpr hx)
      rcases (advanced_mem oldBox votes prior fitsOld j x).mp hj with oldRow|newRow
      · exact unitsOn x (old x ((sourceRows_iff _ _).mpr ⟨j,oldRow⟩))
      · exact unitsOn x (input x (List.mem_append_left _ newRow.1))
    · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp he)
      obtain ⟨j,hj⟩:=(sourceRows_iff _ _).mp (inside x hx)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp ((retained_mem _ _).mpr ⟨j,hj⟩),rfl⟩)
  exact score_on_price_records r w prev units χ cs box rows hp P K v tag wt

end MatchingPTAS.Resources
