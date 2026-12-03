import MatchingPTAS.SamplingCall
import MatchingPTAS.SamplingTrainingLedger
import MatchingPTAS.SamplingDriverDegrees

/-! # Supplying the acquisition certificate from stage-local estimates

Outside the union of failed vertices the physical array stops at a controlled
true load. On that union, one weighted first-failure ledger pays for its
cardinality, eligible load, and contribution to the score comparison. The
remaining missing load is charged once through the physical cover.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver
variable {n : ℕ}

/-- The same weighted exception sum bounds both the exceptional mass and
the number of exceptional original vertices. -/
theorem ledger_parts {V : Type*} (E : Finset V) (h L : V → ℝ) (p : ℝ)
    (nn : ∀ v, 0 ≤ L v) (weighted : ∑ v ∈ E, (1+|h v|)*(1+L v) ≤ p) :
    (E.card:ℝ) ≤ p ∧ ∑ v ∈ E, L v ≤ p := by
  have p1 (v : V) : 1 ≤ (1+|h v|)*(1+L v) := by nlinarith [nn v,abs_nonneg (h v),mul_nonneg (abs_nonneg (h v)) (nn v)]
  have p2 (v : V) : L v ≤ (1+|h v|)*(1+L v) := by nlinarith [abs_nonneg (h v),mul_nonneg (abs_nonneg (h v)) (nn v)]
  have h1 := (Finset.sum_le_sum (s := E) (fun v _ => p1 v)).trans weighted
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h1
  exact ⟨h1,(Finset.sum_le_sum (s := E) (fun v _ => p2 v)).trans weighted⟩

/-- All fields of the rank certificate, derived from initial score error,
numerical one-stage estimate guarantees, the weighted first-failure bound,
and per-stage short-prefix counts. -/
theorem good_rank_from_stages (cfg : Config n) (N : ℕ) (d : Input n) (R : ℕ → Finset (Edge n))
    (a : RankBudget n) (Z : Finset (Fin n)) (cover : ∀ i < N, ∀ e ∈ stage cfg N d R i, e.lo ∈ Z ∨ e.hi ∈ Z)
    (nonneg : ∀ i, 0 ≤ cfg.size i) (simple : ∀ i, (d.training i).second.Nodup)
    (mask : a.C ⊆ a.F) (matching : IsMatching a.comparison) (adm : ∀ e ∈ a.comparison, e.lo ∈ a.F ∧ e.hi ∈ a.F)
    (dom : ∀ w, eligible a.C w ≤ 2*a.score w)
    (θ : ℝ) (hθ : 0 ≤ θ) (tol : ℕ → ℝ) (ht : ∀ i, 0 ≤ tol i)
    (small : a.cap ≤ 3/2) (cap : 1+prefixLoad tol N+θ*(2+prefixLoad tol N) ≤ (a.cap:ℝ))
    (tolerance : prefixLoad tol N ≤ (a.tolerance:ℝ))
    (inc : ∀ v i, i < N → (cfg.size i:ℝ)*neighborLoad (stage cfg N d R i) a.score v ≤
      θ*(1+load i (stage cfg N d R) (fun j => (cfg.size j:ℝ)) a.score v))
    (accurate : ∀ v ∉ a.E, ∀ i < N, |(cfg.size i:ℝ)*neighborLoad (stage cfg N d R i) a.score v-
      observedIncrement cfg d.training v i| ≤ tol i)
    (l1 ledger : ℝ) (scoreMass : ∑ w, |a.score w-eligible a.C w| ≤ l1)
    (exceptions : ∑ v ∈ a.E, (1+|a.score v-eligible a.C v|)*(1+cumulative cfg N d R (eligible a.C) v) ≤ ledger)
    (fitScore : 2*(a.cap:ℝ)*l1+ledger ≤ (a.scoreError:ℝ)) (fitExc : ledger ≤ (a.exceptionLoad:ℝ))
    (α t : ℝ) (hα : 0 ≤ α)
    (prefixCounts : ∀ i < N, ((internalEdges (stage cfg N d R i) a.C \ d.suffix.toFinset).card:ℝ) ≤
      4*α*(internalEdges (stage cfg N d R i) a.C).card+t)
    (fitMissing : 8*α*((Z ∩ a.C).card*(2*(a.cap:ℝ))+ledger)+2*t*(∑ i ∈ range N, (cfg.size i:ℝ)) ≤ (a.missingLoad:ℝ)) :
    GoodRank cfg N d R a ∧
    (∀ v ∉ a.E, cumulative cfg N d R (eligible a.C) v ≤ 2*(a.cap:ℝ)) ∧
    ((a.E.card:ℝ) ≤ ledger ∧ ∑ v ∈ a.E, cumulative cfg N d R (eligible a.C) v ≤ ledger) := by
  let G := stage cfg N d R
  let w i := (cfg.size i:ℝ)
  let Lc := cumulative cfg N d R (eligible a.C)
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; exact_mod_cast nonneg i
  have hn (v : Fin n) : 0 ≤ Lc v := by
    change 0 ≤ ∑ i ∈ range N, w i*neighborLoad (G i) (eligible a.C) v
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (neighborLoad_nonneg (G i) (eligible a.C)
      (fun x => by unfold eligible; split <;> norm_num) v)
  have capθ : (0:ℝ) ≤ prefixLoad tol N := Finset.sum_nonneg (fun i _ => ht i)
  have bn : (0:ℝ) ≤ a.cap := by nlinarith [mul_nonneg hθ (by linarith : 0 ≤ 2+prefixLoad tol N)]
  have tn : (0:ℝ) ≤ a.tolerance := capθ.trans tolerance
  have stops (v : Fin n) (hv : v ∉ a.E) := stopped_bounds cfg d.training simple R N a.score v tol ht θ hθ (inc v) (accurate v hv)
  have nc (v : Fin n) (hv : v ∉ a.E) : Lc v ≤ 2*(a.cap:ℝ) :=
    (eligible_load_le N G w hw a.score a.C dom v).trans (mul_le_mul_of_nonneg_left ((stops v hv).1.trans cap) (by norm_num))
  have parts := ledger_parts a.E (fun v => a.score v-eligible a.C v) Lc ledger hn exceptions
  have scored := error_from_exception_budget N G w hw a.score a.C a.E (2*(a.cap:ℝ)) l1 ledger (by linarith) nc scoreMass exceptions
  have missing := missing_load_budget N G w hw d.suffix.toFinset a.C Z cover α t hα prefixCounts
  have coverLoad := outside_load_cap N G w hw a.C (Z∩a.C) a.E (2*(a.cap:ℝ)) ledger (by linarith) nc parts.2
  refine ⟨⟨mask,matching,adm,by exact_mod_cast bn,small,by exact_mod_cast tn,?_,?_,?_,parts.2.trans fitExc,?_⟩,nc,parts⟩
  · intro v _ hv; exact (stops v hv).1.trans cap
  · intro v hv
    obtain ⟨hm,_,flag⟩ := mem_filter.mp hv
    have lb := (stops v (mem_sdiff.mp hm).2).2 flag
    exact (sub_le_sub_left tolerance _).trans lb
  · calc _ = ∑ v ∈ a.C, |load N G w a.score v-load N G w (eligible a.C) v| := by
            apply Finset.sum_congr rfl; intro v _; exact abs_sub_comm _ _
         _ ≤ _ := scored.trans fitScore
  · exact missing.trans ((add_le_add_left (mul_le_mul_of_nonneg_left coverLoad (by positivity : 0 ≤ 8*α)) _).trans fitMissing)

end MatchingPTAS.Acquisition
