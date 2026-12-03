import MatchingPTAS.SamplingDegreeStep
import MatchingPTAS.SamplingCrop

/-! Interpreting the degree-test bound on the original simple graph. The
test counts observed incident edges. The next graph keeps exactly the
unobserved edges with both endpoints passing that count. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
variable {n m : ℕ}

theorem incidence_map (e : Fin m ↪ Edge n) (S : Finset (Fin m)) (v : Fin n) :
    incident (S.map e) v = (S.filter (fun i => (e i).lo=v ∨ (e i).hi=v)).map e := by
  classical
  ext g
  simp [incident,Edge.Incident]
  grind

def thirdObserved (e : Fin m ↪ Edge n) (z : Fin m → Option Bool) : Finset (Edge n) :=
  (univ.filter fun i => z i=some false).map e

theorem observed_degree (e : Fin m ↪ Edge n) (z : Fin m → Option Bool) (v : Fin n) :
    ((incident (thirdObserved e z) v).card:ℝ) =
    sampledDegree (incidentEdges (fun i => (e i).lo) (fun i => (e i).hi) v) z := by
  classical
  rw [thirdObserved, incidence_map, Finset.card_map, sampledDegree]
  simp only [thirdHit, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul,mul_one]
  congr 2
  ext i
  simp [incidentEdges,eq_comm,and_comm]

def physicalNext (e : Fin m ↪ Edge n) (z : Fin m → Option Bool) (t : ℝ) : Finset (Edge n) :=
  let A := thirdObserved e z
  (univ.map e).filter fun edge => edge∉A ∧ ((incident A edge.lo).card:ℝ)≤t ∧ ((incident A edge.hi).card:ℝ)≤t

theorem remaining_map (e : Fin m ↪ Edge n) (z : Fin m → Option Bool) (t : ℝ) :
    physicalNext e z t = (remainingLabels (fun i => (e i).lo) (fun i => (e i).hi) t z).map e := by
  classical
  ext g
  constructor
  · intro hg
    obtain ⟨hm,ha,hl,hr⟩ := Finset.mem_filter.mp hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm
    apply Finset.mem_map.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,rfl⟩
    · exact fun h => ha (Finset.mem_map.mpr ⟨i,by simp [h],rfl⟩)
    · rwa [← observed_degree]
    · rwa [← observed_degree]
  · intro hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨notSeen,hl,hr⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩,?_,?_,?_⟩
    · intro h
      simpa [thirdObserved,notSeen] using h
    · rwa [observed_degree]
    · rwa [observed_degree]

theorem next_incident_map (e : Fin m ↪ Edge n) (z : Fin m → Option Bool) (t : ℝ) (v : Fin n) :
    incident (physicalNext e z t) v =
    (nextIncident (fun i => (e i).lo) (fun i => (e i).hi) t z v).map e := by
  rw [remaining_map,incidence_map]
  congr 1
  ext i
  simp only [remainingLabels,nextIncident,incidentEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem high_charge_physical (e : Fin m ↪ Edge n) (z : Fin m → Option Bool) (w : Fin n → ℝ) (t d : ℝ) :
    ∑ v ∈ univ.filter (fun v => d < ((incident (physicalNext e z t) v).card:ℝ)),
      w v * (incident (physicalNext e z t) v).card =
    nextHeavy (fun i => (e i).lo) (fun i => (e i).hi) w t d z := by
  classical
  simp only [nextHeavy,next_incident_map,card_map,sum_filter]

end MatchingPTAS.Concentration
