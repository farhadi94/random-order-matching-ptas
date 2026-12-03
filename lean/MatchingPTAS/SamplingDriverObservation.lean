import MatchingPTAS.SamplingDriver

/-! # Physical interval sums in the finite training state -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer LocalPatterns Concentration
variable {n : ℕ}

theorem incident_sum (J : Finset (Edge n)) (T : Finset (Fin n)) (w : Fin n → ℚ) (v : Fin n) :
    ∑ e ∈ J, onlineContribution T w e v = ∑ e ∈ LocalPatterns.incident (internalEdges J T) v, w (opposite e v) := by
  classical
  unfold LocalPatterns.incident internalEdges
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro e _
  by_cases he : e.lo ∈ T ∧ e.hi ∈ T
  · simp only [onlineContribution,if_pos he]
    by_cases l : v=e.lo <;> by_cases r : v=e.hi
    · exact False.elim (ne_of_lt e.lt (l.symm.trans r))
    all_goals simp_all [Edge.Incident,opposite,eq_comm]
  · simp [onlineContribution,he]

/-- The physical two-array update is exactly the signed local estimator times
the stage weight, including inactive vertices and parents seen at other stages. -/
theorem balances_observed (cfg : Config n) (i : ℕ) (s : State n) (b : Batch n) (v : Fin n) (simple : b.second.Nodup) :
    (balances cfg i s b)[v.val] = s.total[v.val] + cfg.size i *
      neighborSum b.reference (internalEdges b.second.toFinset (active s i)) v cfg.radius
        (fun w U => (∑ Q ∈ smallSupports U cfg.support, coeff (cfg.score w) Q/(cfg.referenceRate i)^Q.card)/(cfg.candidateRate i)) := by
  unfold balances neighborSum; rw [fold_at _ _ _ _ _ simple,incident_sum,Finset.mul_sum]; rfl

theorem degree_observed (T : Finset (Fin n)) (xs : List (Edge n)) (v : Fin n) (simple : xs.Nodup) :
    (xs.foldl (update T (fun _ => 1)) (Vector.replicate n 0))[v.val] = (LocalPatterns.incident (internalEdges xs.toFinset T) v).card := by
  rw [fold_at _ _ _ _ _ simple,incident_sum]; simp

theorem failure_trigger (cfg : Config n) (b : ℕ → Batch n) (i : ℕ) (v : Fin n)
    (atStart : exit cfg b i v=i) (gone : exit cfg b (i+1) v=i) :
    (1 ≤ (balances cfg i (run cfg b i) (b i))[v.val] ∧ (run cfg b (i+1)).byLoad[v.val]=true) ∨
    (cfg.degreeLimit i < ((b i).third.foldl (update (postLoad cfg i (run cfg b i) (b i)) (fun _ => 1)) (Vector.replicate n 0))[v.val] ∧
    (run cfg b (i+1)).byLoad[v.val]=false) := by
  classical
  have live : v ∈ active (run cfg b i) i := mem_filter.mpr ⟨mem_univ _,atStart⟩
  have no : v ∉ keepActive cfg i (run cfg b i) (b i) := by intro h; rw [next_stamp,if_pos h] at gone; omega
  have cause : (run cfg b (i+1)).byLoad[v.val] = decide (1 ≤ (balances cfg i (run cfg b i) (b i))[v.val]) := by simp [run,step,live]
  by_cases hLoad : 1 ≤ (balances cfg i (run cfg b i) (b i))[v.val]
  · exact Or.inl ⟨hLoad,by simp [cause,hLoad]⟩
  · refine Or.inr ⟨?_,by simp [cause,hLoad]⟩
    apply lt_of_not_ge; intro h
    apply no; exact mem_filter.mpr ⟨mem_filter.mpr ⟨live,lt_of_not_ge hLoad⟩,h⟩

theorem stopped_cause_fixed (cfg : Config n) (b : ℕ → Batch n) (j N : ℕ) (hj : j ≤ N) (v : Fin n)
    (stopped : exit cfg b j v < j) : (run cfg b N).byLoad[v.val] = (run cfg b j).byLoad[v.val] := by
  induction N,hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have s := earlier_stamp_fixed cfg b j k hk v stopped
    have dead : v ∉ active (run cfg b k) k := by
      intro h; have hs := (mem_filter.mp h).2; change exit cfg b k v=k at hs; omega
    simpa only [run,step,Vector.getElem_ofFn,Fin.eta,if_neg dead] using ih

end MatchingPTAS.SamplingDriver
