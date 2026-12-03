import MatchingPTAS.CausalConditionalKernel
import MatchingPTAS.CausalHashLaw

/-! The actual stamped column can be exposed as the acquisition lemma's
edge-indexed hash before running the rest of the physical program. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration Acquisition SamplingDriver Sampling
open scoped Classical
variable {m n D : ℕ}

theorem numbered_coinLaw {A : Type} [Fintype A] [DecidableEq A] (ids : A ≃ Fin m)
    (p : A→ℚ) (ok : ∀a,0≤p a ∧ p a≤1) :
    (coinLaw (fun i=>p (ids.symm i)) (fun i=>ok (ids.symm i))).map (fun x a=>x (ids a))=coinLaw p ok := by
  let re:=fun (z : Fin m→Bool) (a : A)=>z (ids a)
  let inv:=fun (y : A→Bool) (i : Fin m)=>y (ids.symm i)
  have left (z : Fin m→Bool) : inv (re z)=z:=by funext i;simp [inv,re]
  have right (z : A→Bool) : re (inv z)=z:=by funext i;simp [inv,re]
  let μ:=coinLaw (fun i=>p (ids.symm i)) (fun i=>ok (ids.symm i))
  apply PMF.ext;intro z
  change μ.map re z=_
  rw [PMF.map_apply,tsum_eq_single (inv z) (fun y ne=>by
    have rn : z≠re y:=fun eq=>ne ((left y).symm.trans (congrArg inv eq.symm))
    simp [rn]),if_pos (right z).symm]
  change ENNReal.ofReal ((∏i,Sampling.coin (p (ids.symm i)) (z (ids.symm i)) : ℚ):ℝ)=
    ENNReal.ofReal ((∏a,Sampling.coin (p a) (z a) : ℚ):ℝ)
  exact congrArg (fun v : ℚ=>ENNReal.ofReal v) (ids.symm.prod_comp (fun a=>Sampling.coin (p a) (z a)))

def dates (D m : ℕ) (rates : ℕ→ℚ) :=
  independentFields (fun _ : Fin m=>independentFields (fun i : Fin (D+2)=>Resources.coin (stageRate rates i)))

def stampedBits (D : ℕ) (ids : Edge n ≃ Fin m) (rule : Departure n) (field : Fin m→Fin (D+2)→Bool) :=
  fun e=>field (ids e) (indexRule D rule e)

theorem date_law (D : ℕ) (ids : Edge n ≃ Fin m) (rates : ℕ→ℚ) (cfg : Config n) (N : ℕ) (d : Input n)
    (pos : ∀i,0≤cfg.size i) (bounded : N≤D)
    (rates_eq : ∀j,j≤N → rates j=∑i∈range j,cfg.size i) :
    let f : Departure n:=⟨N,(run cfg d.training N).stamp⟩
    (dates D m rates).map (stampedBits D ids f)=coinLaw (arrivalBias cfg N d.training) (visible_rate_valid cfg N d pos) := by
  intro f
  let pick:=fun (field : Fin m→Fin (D+2)→Bool) (j : Fin m)=>field j (indexRule D f (ids.symm j))
  let put:=fun (y : Fin m→Bool) (e : Edge n)=>y (ids e)
  have same : stampedBits D ids f=put ∘ pick:=by funext z e;simp [stampedBits,put,pick]
  rw [same,←PMF.map_comp]
  have chance (i : Fin m) : suffixChance rates f (ids.symm i)=arrivalBias cfg N d.training (ids.symm i) := by
    simp only [f,suffixChance,arrivalBias,biasFromStamps,departureMass]
    rw [rates_eq _ (min_le_left _ _)]
  rw [show (dates D m rates).map pick=coinLaw (fun i=>arrivalBias cfg N d.training (ids.symm i))
      (fun i=>visible_rate_valid cfg N d pos (ids.symm i)) from
    stamped_column ids.symm rates f bounded _ _ chance]
  exact numbered_coinLaw ids _ _

theorem conditional_hash {S : Type} (D : ℕ) (ids : Edge n ≃ Fin m) (rates : ℕ→ℚ) (cfg : Config n)
    (N : ℕ) (d : Input n) (pos : ∀i,0≤cfg.size i) (bounded : N≤D)
    (rates_eq : ∀j,j≤N → rates j=∑i∈range j,cfg.size i) (future : (Fin m→Fin (D+2)→Bool)→PMF S) :
    let f : Departure n:=⟨N,(run cfg d.training N).stamp⟩
    let hash:=stampedBits D ids f
    let law:=coinLaw (arrivalBias cfg N d.training) (visible_rate_valid cfg N d pos)
    ∃ next : (Edge n→Bool)→PMF S,
      law.bind next=(dates D m rates).bind future ∧ ∀z∈law.support,∀out∈(next z).support,
        ∃x∈(dates D m rates).support,hash x=z ∧ out∈(future x).support := by
  intro f hash law
  have datesEq : (dates D m rates).map hash=law:=date_law D ids rates cfg N d pos bounded rates_eq
  refine ⟨continueAfter (dates D m rates) hash future,?_,?_⟩
  · rw [←datesEq];exact continue_law _ _ _
  · intro z hz out belongs
    exact continue_support _ _ _ (datesEq.symm ▸ hz) belongs

end MatchingPTAS.CausalCall
