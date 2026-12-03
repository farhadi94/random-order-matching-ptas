import MatchingPTAS.SamplingDriverObservation
import MatchingPTAS.DegreeObservation
import MatchingPTAS.ObservedStage

/-! Read the three windows of a stage from a fixed ordered continuation.
The identities hold for every ordering inside a window. The residual graph
after the two array updates is the graph in the degree concentration proof. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset Concentration LocalPatterns LoadTransfer
variable {n m u : ℕ}

def beforeThird (xs : List (Edge n)) (code : Edge n ↪ Fin m) (pair : Fin m → Option Bool) :=
  xs.filter (fun e => decide (pair (code e)=none))

def clockBatch (H : Finset (Edge n)) (xs : List (Edge n)) (code : Edge n ↪ Fin m)
    (pair third : Fin m → Option Bool) : Batch n where
  reference := stageReference H code pair
  second := xs.filter (fun e => decide (pair (code e)=some false))
  third := (beforeThird xs code pair).filter (fun e => decide (third (code e)=some false))

def afterThird (xs : List (Edge n)) (code : Edge n ↪ Fin m) (pair third : Fin m → Option Bool) :=
  (beforeThird xs code pair).filter (fun e => decide (third (code e)≠some false))

theorem active_next (cfg : Config n) (i : ℕ) (s : State n) (b : Batch n)
    (valid : ∀ v : Fin n, s.stamp[v.val] ≤ i) :
    active (step cfg i s b) (i+1) = keepActive cfg i s b := by
  ext v
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,step,Vector.getElem_ofFn]
  change (if v∈keepActive cfg i s b then i+1 else s.stamp[v.val])=i+1 ↔ v∈keepActive cfg i s b
  by_cases h : v∈keepActive cfg i s b
  · simp [h]
  · simp [h,show s.stamp[v.val] ≠ i+1 by have := valid v; omega]

theorem clock_balances (cfg : Config n) (i : ℕ) (s : State n) (H : Finset (Edge n))
    (xs : List (Edge n)) (simple : xs.Nodup) (code : Edge n ↪ Fin m) (pair third : Fin m → Option Bool) (v : Fin n) :
    let J := internalEdges xs.toFinset (active s i)
    let B := clockBatch H xs code pair third
    (balances cfg i s B)[v.val] = s.total[v.val] + cfg.size i *
      observedNeighborEstimate (stageReference H code pair) (stageCandidate J code pair) v cfg.radius cfg.support cfg.score
        (cfg.referenceRate i) (cfg.candidateRate i) := by
  intro J B
  have hrs := balances_observed cfg i s B v (simple.filter _)
  have setEq : internalEdges B.second.toFinset (active s i)=stageCandidate J code pair := by
    ext e
    simp [B,J,clockBatch,internalEdges,stageCandidate,and_assoc,and_left_comm,and_comm]
  rw [setEq,show B.reference = stageReference H code pair from rfl] at hrs
  exact hrs

theorem clock_residual (cfg : Config n) (i : ℕ) (s : State n) (valid : ∀ w : Fin n,s.stamp[w.val] ≤ i)
    (H : Finset (Edge n)) (xs : List (Edge n)) (simple : xs.Nodup) (code : Edge n ↪ Fin m)
    (pair third : Fin m → Option Bool) (e : Fin u ↪ Edge n)
    (enumerate : univ.map e = internalEdges (beforeThird xs code pair).toFinset
      (postLoad cfg i s (clockBatch H xs code pair third))) :
    let B := clockBatch H xs code pair third
    internalEdges (afterThird xs code pair third).toFinset (active (step cfg i s B) (i+1)) =
      physicalNext e (fun j => third (code (e j))) (cfg.degreeLimit i:ℝ) := by
  classical
  intro B
  let T := postLoad cfg i s B
  let A := internalEdges B.third.toFinset T
  let z := fun j => third (code (e j))
  have samp : thirdObserved e z = A := by
    have split : thirdObserved e z = (univ.map e).filter (fun f => third (code f)=some false) := by
      ext f
      constructor
      · rintro h; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j,mem_univ _,rfl⟩,(Finset.mem_filter.mp hj).2⟩
      · rintro h; obtain ⟨hj,hf⟩ := Finset.mem_filter.mp h; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩
    have drawn : univ.map e = internalEdges (beforeThird xs code pair).toFinset T := enumerate
    rw [split,drawn]
    change _ = internalEdges ((beforeThird xs code pair).filter (fun f => decide (third (code f)=some false))).toFinset T
    ext f
    simp only [internalEdges,Finset.mem_filter,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    tauto
  have ds : B.third.Nodup := (simple.filter _).filter _
  have test (v : Fin n) : v∈keepActive cfg i s B ↔ v∈T ∧ ((incident A v).card:ℝ)≤cfg.degreeLimit i := by
    change v∈T.filter _ ↔ _
    rw [Finset.mem_filter,degree_observed T B.third v ds]
    norm_cast
  rw [active_next _ _ _ _ valid]
  change _ = physicalNext e z _
  unfold physicalNext
  rw [samp,enumerate]
  ext g
  simp only [internalEdges,Finset.mem_filter,test]
  have no (h : g∈(beforeThird xs code pair).toFinset) (hl : g.lo∈T) (hr : g.hi∈T) :
      g∉A ↔ third (code g) ≠ some false := by
    simp [A,internalEdges,B,clockBatch,hl,hr,List.mem_toFinset.mp h]
  simp only [afterThird,List.mem_toFinset,List.mem_filter,Bool.decide_coe,decide_eq_true_eq]
  change _ ↔ ((g∈beforeThird xs code pair ∧ g.lo∈T ∧ g.hi∈T) ∧ g∉A ∧ _ ∧ _)
  constructor
  · rintro ⟨⟨hg,hn⟩,⟨hl,dl⟩,hr,dr⟩
    exact ⟨⟨hg,hl,hr⟩,(no (List.mem_toFinset.mpr hg) hl hr).mpr hn,dl,dr⟩
  · rintro ⟨⟨hg,hl,hr⟩,hn,dl,dr⟩
    exact ⟨⟨hg,(no (List.mem_toFinset.mpr hg) hl hr).mp hn⟩,⟨hl,dl⟩,hr,dr⟩

end MatchingPTAS.SamplingDriver
