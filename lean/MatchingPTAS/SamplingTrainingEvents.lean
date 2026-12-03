import MatchingPTAS.SamplingDriverClock
import MatchingPTAS.SamplingDriverDegrees
import MatchingPTAS.ObservedCrop
import MatchingPTAS.TrainingGraphBudget
import MatchingPTAS.ThirdWindow

/-! # Converting observable load and degree events into training ledger inputs

Only the score failures are weighted. Incorrect low-degree departures are
counted separately, since they can affect at most one comparison edge each.
-/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer LocalPatterns Concentration
variable {n m : ℕ}

def scoreFailureSet (H J : Finset (Edge n)) (cfg : Config n) (i : ℕ) (code : Edge n ↪ Fin m) (z : Fin m → Option Bool) (u : ℚ) :=
  univ.filter (fun v => observedError H J code cfg.radius cfg.support cfg.score (cfg.referenceRate i) (cfg.candidateRate i) u v z)

theorem scoreFailureWeight (H J : Finset (Edge n)) (cfg : Config n) (i : ℕ) (code : Edge n ↪ Fin m) (z : Fin m → Option Bool)
    (u : ℚ) (W : Fin n → ℝ) :
    ∑ v ∈ scoreFailureSet H J cfg i code z u, W v =
    eventWeight W (observedError H J code cfg.radius cfg.support cfg.score (cfg.referenceRate i) (cfg.candidateRate i) u) z := by
  classical
  unfold scoreFailureSet eventWeight; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro v _; split <;> simp_all

/-- On every vertex outside the physical finite failure set, the fully scaled
actual array update has the required absolute error against its real neighbor load. -/
theorem scoreFailureAccurate (H J : Finset (Edge n)) (cfg : Config n) (b : ℕ → Batch n) (i : ℕ)
    (code : Edge n ↪ Fin m) (z : Fin m → Option Bool) (u : ℚ) (v : Fin n)
    (good : v ∉ scoreFailureSet H J cfg i code z u)
    (simple : (b i).second.Nodup) (ref : (b i).reference=stageReference H code z)
    (cand : internalEdges (b i).second.toFinset (active (run cfg b i) i)=stageCandidate J code z)
    (size : 0 ≤ cfg.size i) :
    |(cfg.size i:ℝ)*neighborLoad J (fun w => (cfg.score w H:ℝ)) v - observedIncrement cfg b v i| ≤ (cfg.size i:ℝ)*u := by
  classical
  let est := observedNeighborEstimate (stageReference H code z) (stageCandidate J code z) v cfg.radius cfg.support cfg.score (cfg.referenceRate i) (cfg.candidateRate i)
  let trueSum := ∑ e ∈ LocalPatterns.incident J v, cfg.score (opposite e v) H
  have err : |est-trueSum| ≤ u := by
    apply le_of_lt; apply lt_of_not_ge; intro bad
    apply good; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    exact decide_eq_true bad
  have obs : (run cfg b (i+1)).total[v.val] = (run cfg b i).total[v.val]+cfg.size i*est := by
    have eq := balances_observed cfg i (run cfg b i) (b i) v simple
    rw [ref,cand] at eq; exact eq
  have target : neighborLoad J (fun w => (cfg.score w H:ℝ)) v = (trueSum:ℝ) := by
    rw [neighborLoad_edges]; dsimp [trueSum]; push_cast; rfl
  have e : |trueSum-est| ≤ u := (abs_sub_comm _ _).le.trans err
  rw [target,observedIncrement,obs]; push_cast
  have alg : (cfg.size i:ℝ)*(trueSum:ℝ) - (((run cfg b i).total[v.val]:ℝ)+(cfg.size i:ℝ)*(est:ℝ)-((run cfg b i).total[v.val]:ℝ)) =
      (cfg.size i:ℝ)*((trueSum:ℝ)-est) := by ring
  rw [alg,abs_mul,abs_of_nonneg (by exact_mod_cast size : (0:ℝ) ≤ cfg.size i)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast e) (by exact_mod_cast size)

theorem true_degree_count (G : Finset (Edge n)) (v : Fin n) :
    neighborLoad G (fun _ => (1:ℝ)) v = (LocalPatterns.incident G v).card := by rw [neighborLoad_edges]; simp

/-- The half-scale invariant from GraphBudget pays all incidences above any
larger degree cutoff used by the first-failure ledger. -/
theorem graph_budget_overscale (G : Finset (Edge n)) (W : Fin n → ℝ) (N j : ℕ) (r D : ℝ)
    (budget : GraphBudget G W N j r) (nw : ∀ v, 0 ≤ W v) (pos : 0<N) (half : ((N/2:ℕ):ℝ) ≤ D) :
    ∑ v, W v*(if D < neighborLoad G (fun _ => 1) v then neighborLoad G (fun _ => 1) v else 0) ≤ r/(N:ℝ)^j := by
  classical
  simp_rw [true_degree_count]
  let T := univ.filter (fun v => D < ((LocalPatterns.incident G v).card:ℝ))
  have eq : (∑ v, W v*(if D < ((LocalPatterns.incident G v).card:ℝ) then ((LocalPatterns.incident G v).card:ℝ) else 0)) =
      ∑ v ∈ T, W v*(LocalPatterns.incident G v).card := by simp [T,Finset.sum_filter,mul_ite]
  have sub : T ⊆ highVertices G (N/2) := by
    intro v hv; have hh := half.trans_lt (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,by exact_mod_cast hh⟩
  rw [eq]; apply (le_div_iff₀ (pow_pos (by exact_mod_cast pos) j)).mpr
  apply le_trans _ budget.heavy
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => mul_nonneg (nw v) (Nat.cast_nonneg _))) (by positivity)

def lowRemovalSet (G Q : Finset (Edge n)) (D t : ℝ) :=
  (lowVertices G D).filter (fun v => t < ((LocalPatterns.incident Q v).card:ℝ))

/-- The third-window theorem measures the post-load, still-unseen graph K.
Its low-removal set controls the earlier stage-start graph G as well. -/
theorem removed_is_large (G K Q : Finset (Edge n)) (sub : Q ⊆ K) (stageSub : K ⊆ G)
    (D t : ℝ) (ht : 0 ≤ t) (v : Fin n) (hit : t < (LocalPatterns.incident Q v).card)
    (ok : v ∉ lowRemovalSet K Q D t) : D/4 ≤ neighborLoad G (fun _ => 1) v := by
  classical
  rw [true_degree_count]; by_contra! small
  have incl {A B : Finset (Edge n)} (hs : A ⊆ B) : LocalPatterns.incident A v ⊆ LocalPatterns.incident B v :=
    fun e he => mem_filter.mpr ⟨hs (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have d1 : ((LocalPatterns.incident Q v).card:ℝ) ≤ (LocalPatterns.incident K v).card := by exact_mod_cast Finset.card_le_card (incl sub)
  have d2 : ((LocalPatterns.incident K v).card:ℝ) ≤ (LocalPatterns.incident G v).card := by exact_mod_cast Finset.card_le_card (incl stageSub)
  apply ok; apply mem_filter.mpr; refine ⟨mem_filter.mpr ⟨mem_univ _,?_,d2.trans small.le⟩,hit⟩
  exact_mod_cast ((ht.trans_lt hit).trans_le d1)

/-- Only the number of erroneously rejected low vertices enters this bound. Their
eligible masses need no extra payment because the reverse charge retains its
original exceptional set E. -/
theorem degree_departure_cost_with_low (cfg : Config n) (b : ℕ → Batch n) (N : ℕ)
    (G : ℕ → Finset (Edge n)) (C E L : Finset (Fin n)) (D : ℕ → ℝ)
    (nonneg : ∀ i, 0 ≤ cfg.size i) (B T K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K/4-B)
    (normal : ∀ v ∉ E, load N G (fun j => (cfg.size j:ℝ)) (eligible C) v ≤ B)
    (err : ∑ v ∈ E, load N G (fun j => (cfg.size j:ℝ)) (eligible C) v ≤ T)
    (scale : ∀ i < N, K ≤ (cfg.size i:ℝ)*D i)
    (large : ∀ v ∈ degreeDepartures cfg b N C, v ∉ E → v ∉ L →
      D (exit cfg b N v)/4 ≤ neighborLoad (G (exit cfg b N v)) (fun _ => 1) v) :
    ((degreeDepartures cfg b N C).card:ℝ)*(K/4-B) ≤ Cᶜ.card*B+T+((E.card:ℝ)+L.card)*(K/4-B) := by
  classical
  let X := degreeDepartures cfg b N C
  let a j := (cfg.size j:ℝ)
  have ha (i : ℕ) : 0 ≤ a i := by dsimp [a]; exact_mod_cast nonneg i
  have sub : X \ (E ∪ L) ⊆ C := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  have valid : ∀ v ∈ X \ (E ∪ L), exit cfg b N v<N := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.1
  have pos (v : Fin n) (j : ℕ) : 0 ≤ a j*neighborLoad (G j) (eligible C) v :=
    mul_nonneg (ha j) (neighborLoad_nonneg _ _ (fun w => by unfold eligible; split <;> norm_num) v)
  have pay (v : Fin n) (hv : v ∈ X \ (E ∪ L)) : K/4-B ≤ a (exit cfg b N v)*neighborLoad (G (exit cfg b N v)) (eligible Cᶜ) v := by
    have hr := mem_sdiff.mp hv
    have ex : v ∉ E := fun h => hr.2 (mem_union_left _ h)
    have low : v ∉ L := fun h => hr.2 (mem_union_right _ h)
    have one := Finset.single_le_sum (s := range N) (a := exit cfg b N v) (fun j _ => pos v j) (mem_range.mpr (valid v hv))
    exact degree_removal_payment _ _ _ _ _ _ _ (ha _) (large v hr.1 ex low) (scale _ (valid v hv)) (one.trans (normal v ex))
  have charged := charge_removals N G a ha C Cᶜ (X \ (E ∪ L)) sub (exit cfg b N) valid (K/4-B) pay
  have ub := outside_load_cap N G a ha C Cᶜ E B T hB normal err
  have counts : ((X \ (E ∪ L)).card:ℝ) + (X ∩ (E ∪ L)).card = X.card := by exact_mod_cast Finset.card_sdiff_add_card_inter X (E ∪ L)
  have small : ((X ∩ (E ∪ L)).card:ℝ) ≤ (E.card:ℝ)+L.card := by
    exact_mod_cast ((Finset.card_le_card (Finset.inter_subset_right : X ∩ (E ∪ L) ⊆ E ∪ L)).trans (Finset.card_union_le E L))
  change (X.card:ℝ)*(K/4-B) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right small hK,congrArg (fun t : ℝ => t*(K/4-B)) counts]

def thirdGraph (cfg : Config n) (b : ℕ → Batch n) (i : ℕ) :=
  internalEdges (b i).third.toFinset (postLoad cfg i (run cfg b i) (b i))

/-- On the realized driver, the aggregate degree-removal payment uses exactly
the low-cardinality failure statistic in the physical third-window theorem. -/
theorem drive_degree_from_events (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (simple : ∀ i, (b i).third.Nodup)
    (G K : ℕ → Finset (Edge n)) (sub : ∀ i < N, thirdGraph cfg b i ⊆ K i) (prior : ∀ i < N, K i ⊆ G i)
    (C E : Finset (Fin n)) (D : ℕ → ℝ) (nonnegative : ∀ i, 0 ≤ cfg.size i) (lim : ∀ i < N, 0 ≤ cfg.degreeLimit i)
    (B T A : ℝ) (hB : 0 ≤ B) (margin : 0 ≤ A/4-B)
    (cap : ∀ v ∉ E, load N G (fun i => (cfg.size i:ℝ)) (eligible C) v ≤ B)
    (err : ∑ v ∈ E, load N G (fun i => (cfg.size i:ℝ)) (eligible C) v ≤ T)
    (scale : ∀ i < N, A ≤ (cfg.size i:ℝ)*D i) (low : ℕ → ℝ)
    (few : ∀ i < N, ((lowRemovalSet (K i) (thirdGraph cfg b i) (D i) (cfg.degreeLimit i)).card:ℝ) ≤ low i) :
    ((degreeDepartures cfg b N C).card:ℝ)*(A/4-B) ≤ Cᶜ.card*B+T+((E.card:ℝ)+∑ i ∈ range N,low i)*(A/4-B) := by
  let bad i := lowRemovalSet (K i) (thirdGraph cfg b i) (D i) (cfg.degreeLimit i)
  let L := (range N).biUnion bad
  have lc : (L.card:ℝ) ≤ ∑ i ∈ range N,low i := by
    have raw : (L.card:ℝ) ≤ ∑ i ∈ range N,((bad i).card:ℝ) := by exact_mod_cast (Finset.card_biUnion_le : L.card ≤ ∑ i ∈ range N,(bad i).card)
    exact raw.trans (Finset.sum_le_sum (fun i hi => few i (mem_range.mp hi)))
  have large (v : Fin n) (hv : v ∈ degreeDepartures cfg b N C) (_ : v ∉ E) (out : v ∉ L) :
      D (exit cfg b N v)/4 ≤ neighborLoad (G (exit cfg b N v)) (fun _ => 1) v := by
    let i := exit cfg b N v
    have witness := departure_degree_witness cfg b N v C hv simple
    have hi : i < N := witness.1
    have outside : v ∉ bad i := fun h => out (mem_biUnion.mpr ⟨i,mem_range.mpr hi,h⟩)
    apply removed_is_large (G i) (K i) (thirdGraph cfg b i) (sub i hi) (prior i hi) (D i) (cfg.degreeLimit i) (by exact_mod_cast lim i hi) v _ outside
    exact_mod_cast witness.2
  have x := degree_departure_cost_with_low cfg b N G C E L D nonnegative B T A hB margin cap err scale large
  nlinarith [mul_le_mul_of_nonneg_right lc margin]

end MatchingPTAS.SamplingDriver
