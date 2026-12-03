import MatchingPTAS.CausalReplayWindow

/-! An event on the continuation is charged on exactly the original-edge
coordinates of the incoming archive. The continuation may inspect all
other clock coordinates, and both the seed and cut. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Concentration
open scoped Classical NNReal ENNReal

theorem supported_fault_le {A T : Type} (p : PMF A) (k : A→PMF T) (E : Set T) (B : Set A)
    (safe : ∀a∈p.support,a∉B→∀y∈(k a).support,y∉E) :
    (p.bind k).toOuterMeasure E≤p.toOuterMeasure B := by
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases bx : x∈B
  · rw [Set.indicator_of_mem bx]
    have total : (k x).toOuterMeasure Set.univ=1:=((k x).toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
    exact mul_le_of_le_one_right' (((k x).toOuterMeasure.mono (Set.subset_univ E)).trans_eq total)
  · rw [Set.indicator_of_notMem bx]
    by_cases hx : x∈p.support
    · have zero : (k x).toOuterMeasure E=0:=((k x).toOuterMeasure_apply_eq_zero_iff _).mpr
        (Set.disjoint_left.mpr fun y hy=>safe x hx bx y hy)
      simp [zero]
    · simp [(p.apply_eq_zero_iff _).mpr hx]

theorem projected_fault {m v : ℕ} {U T : Type} (inc : Fin v ↪ Fin m) (μ : PMF Bool) (ν : PMF U)
    (k : (Fin m→Bool)→U→PMF T) (E : Set T) (B : Set ((Fin v→Bool)×U))
    (safe : ∀z∈(independentFields (fun _ : Fin m=>μ)).support,∀u∈ν.support,
      ((fun j=>z (inc j)),u)∉B→∀y∈(k z u).support,y∉E) :
    let p:=independentFields (fun _ : Fin m=>μ)
    let q:=independentFields (fun _ : Fin v=>μ)
    ((p.bind (fun z=>ν.bind (k z))).toOuterMeasure E).toReal≤
      ((q.bind (fun a=>ν.map (fun u=>(a,u)))).toOuterMeasure B).toReal := by
  intro p q
  let proj:=fun (z : Fin m→Bool) (j : Fin v)=>z (inc j)
  let both:=p.bind (fun z=>ν.map (fun u=>(z,u)))
  let pair:=fun (zu : (Fin m→Bool)×U)=>(proj zu.1,zu.2)
  have marginal : both.map pair=q.bind (fun a=>ν.map (fun u=>(a,u))) := by
    have sub : p.map proj=q:=project_fields (fun _ : Fin m=>μ) inc
    rw [←sub,PMF.bind_map]
    simp only [both,PMF.map_bind,PMF.map_comp,Function.comp_def,pair]
  have combined : both.bind (fun zu=>k zu.1 zu.2)=p.bind (fun z=>ν.bind (k z)) := by
    simp [both,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [←combined,←marginal,PMF.toOuterMeasure_map_apply]
  apply ENNReal.toReal_mono (by rw [PMF.toOuterMeasure_apply];exact both.tsum_coe_indicator_ne_top _)
  apply supported_fault_le
  intro zu joint outside
  obtain ⟨z,hit,u⟩:=(PMF.mem_support_bind_iff _ _ _).mp joint
  obtain ⟨c,hc,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp u
  exact safe z hit c hc outside

end MatchingPTAS.CausalCall
