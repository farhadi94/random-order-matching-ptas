import MatchingPTAS.CausalColumnIndependence
import MatchingPTAS.CausalCallCalibration
import MatchingPTAS.SamplingGroupedCoins

/-! After exposing the stamped bit of each original label, the remaining
physical randomness can still drive an arbitrary continuation. Conditioning
uses a fibre kernel so the continuation may depend on unused bits as well. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Concentration EndpointSample Resources
open scoped Classical NNReal ENNReal

def fiberDraw {A B : Type*} (p : PMF A) (f : A→B) (b : B) : PMF A :=
  if h : ∃x∈({x|f x=b}:Set A),x∈p.support then p.filter {x|f x=b} h else p

theorem fiber_has {A B : Type*} (p : PMF A) (f : A→B) (b : B) (visible : b∈(p.map f).support)
    {x : A} (used : x∈(fiberDraw p f b).support) : f x=b ∧ x∈p.support := by
  obtain ⟨z,hz,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp visible
  have yes : ∃x∈({x|f x=b}:Set A),x∈p.support:=⟨z,eq,hz⟩
  unfold fiberDraw at used
  rw [dif_pos yes] at used
  exact (PMF.mem_support_filter_iff yes).mp used

theorem fiber_factor {A B : Type*} (p : PMF A) (f : A→B) :
    (p.map f).bind (fiberDraw p f)=p := by
  apply PMF.ext;intro x
  rw [PMF.bind_apply,tsum_eq_single (f x) (fun b ne=>by
    by_cases h : b∈(p.map f).support
    · rw [show fiberDraw p f b x=0 from ((fiberDraw p f b).apply_eq_zero_iff _).mpr
        (fun m=>ne (fiber_has p f b h m).1.symm),mul_zero]
    · rw [((p.map f).apply_eq_zero_iff _).mpr h,zero_mul])]
  by_cases possible : f x∈(p.map f).support
  · obtain ⟨w,hw,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp possible
    have yes : ∃y∈({y|f y=f x}:Set A),y∈p.support:=⟨w,eq,hw⟩
    have denom : (∑' y,({y|f y=f x}:Set A).indicator p y)=(p.map f) (f x) := by
      rw [PMF.map_apply]
      congr 1;funext y;by_cases same : f y=f x <;> simp [Set.indicator,same,eq_comm]
    rw [fiberDraw,dif_pos yes,PMF.filter_apply,Set.indicator_of_mem (show x∈({y|f y=f x}:Set A) from rfl),denom]
    calc
      (p.map f) (f x)*(p x*((p.map f) (f x))⁻¹) = p x*((p.map f) (f x)*((p.map f) (f x))⁻¹) := by ac_rfl
      _ = p x := by rw [ENNReal.mul_inv_cancel (((p.map f).apply_pos_iff _).mpr possible).ne' ((p.map f).apply_ne_top _),mul_one]
  · have dead : x∉p.support:=fun hx=>possible ((PMF.mem_support_map_iff _ _ _).mpr ⟨x,hx,rfl⟩)
    rw [((p.map f).apply_eq_zero_iff _).mpr possible,(p.apply_eq_zero_iff _).mpr dead,zero_mul]

def continueAfter {A B S : Type*} (p : PMF A) (f : A→B) (next : A→PMF S) (b : B) :=
  (fiberDraw p f b).bind next

theorem continue_law {A B S : Type*} (p : PMF A) (f : A→B) (next : A→PMF S) :
    (p.map f).bind (continueAfter p f next)=p.bind next := by
  unfold continueAfter
  rw [←PMF.bind_bind,fiber_factor]

theorem continue_support {A B S : Type*} (p : PMF A) (f : A→B) (next : A→PMF S) {b : B} {z : S}
    (good : b∈(p.map f).support) (out : z∈(continueAfter p f next b).support) :
    ∃x∈p.support,f x=b ∧ z∈(next x).support := by
  obtain ⟨x,hx,hz⟩:=(PMF.mem_support_bind_iff _ _ _).mp out
  exact ⟨x,(fiber_has p f b good hx).2,(fiber_has p f b good hx).1,hz⟩

private theorem single_coin (p : ℚ) (h : 0≤p ∧ p≤1) (b : Bool) :
    ((Resources.coin p) b).toReal=(Sampling.coin p b:ℝ) := by
  let q : ℝ≥0:=⟨(p:ℝ),by exact_mod_cast h.1⟩
  have hq : q≤1:=by change (p:ℝ)≤1;exact_mod_cast h.2
  rw [calibrated_coin p h.1 h.2 q hq rfl]
  cases b
  · change ((1-q:ℝ≥0):ℝ)=((1-p:ℚ):ℝ)
    rw [NNReal.coe_sub hq,Rat.cast_sub,Rat.cast_one];rfl
  · rfl

theorem independent_coinLaw {m : ℕ} (p : Fin m→ℚ) (hp : ∀i,0≤p i ∧ p i≤1) :
    independentFields (fun i=>Resources.coin (p i))=coinLaw p hp := by
  apply PMF.ext;intro z
  rw [←ENNReal.ofReal_toReal ((independentFields _).apply_ne_top z),fields_mass]
  change ENNReal.ofReal (∏i,((Resources.coin (p i)) (z i)).toReal)=ENNReal.ofReal (maskMass p z)
  simp only [maskMass,single_coin _ (hp _) _,Rat.cast_prod]

/-- The graph labels may be indexed by an arbitrary permutation of their
finite universe. A new column produces the exact independent bias law
at the stamped stage of each edge. -/
theorem stamped_column {n m D : ℕ} (edge : Fin m→Edge n) (rates : ℕ→ℚ) (rule : Departure n) (bounded : rule.stages≤D)
    (p : Fin m→ℚ) (hp : ∀i,0≤p i ∧ p i≤1) (atEdge : ∀i,suffixChance rates rule (edge i)=p i) :
    (independentFields (fun _ : Fin m=>independentFields
        (fun i : Fin (D+2)=>Resources.coin (stageRate rates i)))).map
      (fun field j=>field j (indexRule D rule (edge j)))=coinLaw p hp := by
  rw [fields_map (fun _ : Fin m=>independentFields (fun i : Fin (D+2)=>Resources.coin (stageRate rates i))) (fun (j : Fin m) (row : Fin (D+2)→Bool)=>row (indexRule D rule (edge j))),←independent_coinLaw]
  congr 1;funext j
  rw [field_eval,picked_rate _ _ _ _ bounded,atEdge]

end MatchingPTAS.CausalCall
