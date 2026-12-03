import MatchingPTAS.SamplingDriverObservation
import MatchingPTAS.SamplingFirstFailure
import MatchingPTAS.SamplingDegreeRemoval

/-! # Cumulative bounds at the actual array stopping times -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer LocalPatterns
variable {n : ℕ}

def observedIncrement (cfg : Config n) (b : ℕ → Batch n) (v : Fin n) (i : ℕ) : ℝ :=
  ((run cfg b (i+1)).total[v.val]:ℝ)-((run cfg b i).total[v.val]:ℝ)

theorem observed_prefix (cfg : Config n) (b : ℕ → Batch n) (v : Fin n) (i : ℕ) :
    prefixLoad (observedIncrement cfg b v) i = ((run cfg b i).total[v.val]:ℝ) := by
  unfold prefixLoad observedIncrement; rw [Finset.sum_range_sub (fun j => ((run cfg b j).total[v.val]:ℝ)) i]; simp [run,initial]

theorem live_balance (cfg : Config n) (b : ℕ → Batch n) (i : ℕ) (v : Fin n)
    (live : exit cfg b i v=i) : (run cfg b i).total[v.val] < 1 := by
  cases i with
  | zero => simp [run,initial]
  | succ i =>
    rw [next_stamp] at live; split at live
    · rename_i p; obtain ⟨h,_⟩ := mem_filter.mp p
      exact (mem_filter.mp h).2
    · exfalso; have := exit_le cfg b i v; omega

private theorem contribution_inactive (T : Finset (Fin n)) (w : Fin n → ℚ) (v : Fin n) (hv : v ∉ T)
    (e : Edge n) : onlineContribution T w e v = 0 := by
  by_cases hh : e.lo ∈ T ∧ e.hi ∈ T
  · have l : e.lo ≠ v := fun h => hv (h ▸ hh.1)
    have r : e.hi ≠ v := fun h => hv (h ▸ hh.2)
    simp [onlineContribution,hh,l,r]
  · simp [onlineContribution,hh]

theorem inactive_total (cfg : Config n) (b : ℕ → Batch n) (i : ℕ) (v : Fin n)
    (hv : v ∉ active (run cfg b i) i) (simple : (b i).second.Nodup) :
    (run cfg b (i+1)).total[v.val]=(run cfg b i).total[v.val] := by
  change (balances cfg i _ _)[v.val]=_
  unfold balances; rw [fold_at _ _ _ _ _ simple]; simp [contribution_inactive _ _ _ hv]

theorem flag_balance (cfg : Config n) (b : ℕ → Batch n) (simple : ∀ i, (b i).second.Nodup)
    (N : ℕ) (v : Fin n) (flag : (run cfg b N).byLoad[v.val]=true) : 1 ≤ (run cfg b N).total[v.val] := by
  induction N with
  | zero => simp [run,initial] at flag
  | succ i ih =>
    by_cases h : v ∈ active (run cfg b i) i
    · simpa [run,step,h] using flag
    · have ff : (run cfg b i).byLoad[v.val]=true := by simpa [run,step,h] using flag
      rw [inactive_total cfg b i v h (simple i)]; exact ih ff

theorem no_incident_inactive (R : ℕ → Finset (Edge n)) (st : Fin n → ℕ) (i : ℕ) (v : Fin n) (hv : ¬ i ≤ st v)
    (h : Fin n → ℝ) : neighborLoad (stageGraph R st i) h v = 0 := by
  classical
  rw [neighborLoad_edges]; apply Finset.sum_eq_zero; intro e he
  obtain ⟨hm,inc⟩ := mem_filter.mp he
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hm
  rcases inc with e1 | e2
  · exact False.elim (hv (e1 ▸ (mem_filter.mp hl).2))
  · exact False.elim (hv (e2 ▸ (mem_filter.mp hr).2))

theorem live_before_neighbors (cfg : Config n) (b : ℕ → Batch n) (R : ℕ → Finset (Edge n))
    (N : ℕ) (h : Fin n → ℝ) (v : Fin n) (i : ℕ) (hi : i < N)
    (ht : neighborLoad (stageGraph R (exit cfg b N) i) h v ≠ 0) :
    prefixLoad (observedIncrement cfg b v) i ≤ 1 := by
  rw [observed_prefix]
  have live : exit cfg b i v=i := by
    by_contra hn
    have hh : exit cfg b i v < i := by have := exit_le cfg b i v; omega
    have cut : ¬ i ≤ exit cfg b N v := by rw [earlier_stamp_fixed cfg b i N hi.le v hh]; omega
    exact ht (by rw [no_incident_inactive R _ i v cut])
  exact_mod_cast (live_balance cfg b i v live).le

theorem live_before_increment (cfg : Config n) (b : ℕ → Batch n) (R : ℕ → Finset (Edge n))
    (N : ℕ) (h : Fin n → ℝ) (v : Fin n) (i : ℕ) (hi : i < N)
    (ht : (cfg.size i:ℝ)*neighborLoad (stageGraph R (exit cfg b N) i) h v ≠ 0) :
    prefixLoad (observedIncrement cfg b v) i ≤ 1 :=
  live_before_neighbors cfg b R N h v i hi (mul_ne_zero_iff.mp ht).2

/-- Once each realized stage is within its stated additive error on a vertex,
the actual array's stopping rule gives both the upper true-load cap and the
near-tight lower bound on a reported load-trigger departure. -/
theorem stopped_bounds (cfg : Config n) (b : ℕ → Batch n) (simple : ∀ i, (b i).second.Nodup)
    (R : ℕ → Finset (Edge n)) (N : ℕ) (h : Fin n → ℝ) (v : Fin n) (tol : ℕ → ℝ) (htol : ∀ i, 0 ≤ tol i)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (inc : ∀ i < N, (cfg.size i:ℝ)*neighborLoad (stageGraph R (exit cfg b N) i) h v ≤
      θ*(1+load i (stageGraph R (exit cfg b N)) (fun j => (cfg.size j:ℝ)) h v))
    (accurate : ∀ i < N, |(cfg.size i:ℝ)*neighborLoad (stageGraph R (exit cfg b N) i) h v-observedIncrement cfg b v i| ≤ tol i) :
    let L := load N (stageGraph R (exit cfg b N)) (fun j => (cfg.size j:ℝ)) h v
    L ≤ 1+prefixLoad tol N + θ*(2+prefixLoad tol N) ∧
    ((run cfg b N).byLoad[v.val]=true → 1-prefixLoad tol N ≤ L) := by
  let truth i := (cfg.size i:ℝ)*neighborLoad (stageGraph R (exit cfg b N) i) h v
  refine ⟨stopped_prefix_upper truth (observedIncrement cfg b v) tol θ hθ htol N N le_rfl inc (live_before_increment cfg b R N h v) accurate,?_⟩
  intro flag; apply stopped_prefix_lower truth (observedIncrement cfg b v) tol N N le_rfl htol accurate
  rw [observed_prefix]; exact_mod_cast flag_balance cfg b simple N v flag

end MatchingPTAS.SamplingDriver
