import MatchingPTAS.TrainingDegreeTransition
import MatchingPTAS.TrainingRun

/-! The residual graph and the erroneous low-degree removals of the third
window are determined by exactly the records that the stream driver reads.
The post-load graph is fixed before the first record of this window. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer Concentration LocalPatterns
open scoped Classical

def afterLoadGraph (cfg : Config n) (i : ℕ) (s : State n) (H : Finset (Edge n)) (xs : List (Edge n))
    (code : Edge n ↪ Fin m) (pair : Fin m → Option Bool) :=
  internalEdges (beforeThird xs code pair).toFinset (postLoad cfg i s (clockBatch H xs code pair (fun _ => none)))

theorem afterLoad_sub (cfg : Config n) (i : ℕ) (s : State n) (H : Finset (Edge n)) (xs : List (Edge n))
    (code : Edge n ↪ Fin m) (pair : Fin m → Option Bool) :
    afterLoadGraph cfg i s H xs code pair ⊆ internalEdges xs.toFinset (active s i) := by
  intro f hf
  obtain ⟨arr,left,right⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp arr)).1,
    (mem_filter.mp left).1,(mem_filter.mp right).1⟩

theorem next_graph_and_counts (cfg : Config n) (i : ℕ) (s : State n)
    (valid : ∀ v : Fin n,s.stamp[v.val] ≤ i) (H : Finset (Edge n)) (xs : List (Edge n)) (simple : xs.Nodup)
    (code : Edge n ↪ Fin m) (pair third : Fin m → Option Bool) :
    let J := afterLoadGraph cfg i s H xs code pair
    let e := edgeIndex J
    let B := clockBatch H xs code pair third
    let z := fun j => third (code (e j))
    (internalEdges (afterThird xs code pair third).toFinset (active (step cfg i s B) (i+1)) =
      physicalNext e z (cfg.degreeLimit i:ℝ)) ∧
    internalEdges B.third.toFinset (postLoad cfg i s B)=thirdObserved e z := by
  intro J e B z
  have enum : univ.map e=internalEdges (beforeThird xs code pair).toFinset (postLoad cfg i s B) := edgeIndex_graph J
  refine ⟨clock_residual cfg i s valid H xs simple code pair third e enum,?_⟩
  have sampled : thirdObserved e z = (univ.map e).filter (fun f => third (code f)=some false) := by
    ext f;constructor
    · rintro h;obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact mem_filter.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,(mem_filter.mp hj).2⟩
    · rintro h;obtain ⟨hj,hit⟩ := mem_filter.mp h;obtain ⟨j,_,rfl⟩ := mem_map.mp hj
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩
  rw [sampled,enum]
  ext f
  simp only [internalEdges,clockBatch,B,Finset.mem_filter,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  tauto

theorem residual_confidence (j h : ℕ) {E c : ℝ} (enough : 3≤E) (cpos : 0<c) :
    ∃ (N₀ : ℕ) (b : ℝ) (s' : ℕ), 0<b ∧ ∀ {n m M N N' ℓ : ℕ} {r D d : ℝ},
    8≤M → N₀≤N → (2^M)^6≤N → 0<ℓ → b*(1+ℓ)^s'≤r → 0<D → 3*D/4≤d → N/4≤d → d≤N → N/4≤D →
    0<N' → N'≤N → d≤((N'/2:ℕ):ℝ) →
    ∀ (cfg : Config n) (i : ℕ) (s : State n) (_ : ∀ v : Fin n,s.stamp[v.val] ≤ i)
      (G P H : Finset (Edge n)) (_ : Feasible G P) (_ : ∀ Q, Feasible G Q → Q.card≤P.card) (_ : (P.card:ℝ)≤r)
      (xs : List (Edge n)) (_ : xs.Nodup) (_ : xs.toFinset⊆G) (code : Edge n ↪ Fin m) (pair : Fin m → Option Bool)
      (w : Fin n → ℝ) (_ : ∀ v,1≤w v ∧ w v≤c*(1+ℓ)^h) (_ : ∑ v,(w v-1)^2≤E*r)
      (_ : GraphBudget (internalEdges xs.toFinset (active s i)) w N j r),
    let q := 1/(dyadicCutoff M N:ℚ)
    let t := (q:ℝ)*D/2
    (cfg.degreeLimit i:ℝ)=t →
    ∀ {T : Type} (rest : Fin m → Finset T) (_ : ∀ i,(rest i).Nonempty) (phase : Fin m → T → Option Bool)
      (_ : ∀ i,((rest i).filter (fun x => phase i x=some true)).card=0)
      (_ : ∀ i,(((rest i).filter (fun x => phase i x=some false)).card:ℝ)=(q:ℝ)*(rest i).card),
    let J := afterLoadGraph cfg i s H xs code pair
    let third := fun (ω : Fin m → T) k => phase k (ω k)
    let B := fun ω => clockBatch H xs code pair (third ω)
    let next := fun ω => internalEdges (afterThird xs code pair (third ω)).toFinset (active (step cfg i s (B ω)) (i+1))
    let counts := fun ω => internalEdges (B ω).third.toFinset (postLoad cfg i s (B ω))
    (∑ ω∈Fintype.piFinset rest, if ¬GraphBudget (next ω) w N' j r ∨
      r/(N:ℝ)^j ≤ (((lowVertices J D).filter (fun v => t < ((incident (counts ω) v).card:ℝ))).card:ℝ)
      then (1:ℝ) else 0)/(Fintype.piFinset rest).card ≤ 2*(1+n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨N₀,b,s',hb,step⟩ := degree_transition j h (by linarith : 0<E) cpos
  refine ⟨N₀,b,s',hb,?_⟩
  intro n m M N N' ℓ r D d hM n0 grid hl rank dp dd nd du dn np dec cut cfg i s valid G P H feas maxP small xs simple original code pair w hw sq budget q t limit T rest available phase first second J third B next counts
  have sub := afterLoad_sub cfg i s H xs code pair
  have rp : 0≤r := (Nat.cast_nonneg (α:=ℝ) P.card).trans small
  have bound : (J.card:ℝ)≤E*r*N :=
    (show (J.card:ℝ)≤(internalEdges xs.toFinset (active s i)).card by exact_mod_cast Finset.card_le_card sub).trans
      (budget.size.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right enough rp) (Nat.cast_nonneg _)))
  let Z := coveredVertices P
  have cover (f) (hf : f∈J) := maximum_covers feas maxP (original (Finset.mem_filter.mp (sub hf)).1)
  have zcap : (Z.card:ℝ)≤2*r := (show (Z.card:ℝ)≤2*(P.card:ℝ) by exact_mod_cast card_coveredVertices_le P).trans
    (mul_le_mul_of_nonneg_left small (by norm_num))
  have physical := step hM n0 grid hl rank dp dd nd du dn np dec cut J bound code Z cover zcap w hw sq rest available phase first second
  let e := edgeIndex J
  have graph (ω) : next ω=physicalNext e (fun j => third ω (code (e j))) t := by
    rw [←limit];exact (next_graph_and_counts cfg i s valid H xs simple code pair (third ω)).1
  have eq (ω) : counts ω=thirdObserved e (fun j => third ω (code (e j))) :=
    (next_graph_and_counts cfg i s valid H xs simple code pair (third ω)).2
  simp_rw [graph,eq]
  exact physical

end MatchingPTAS.SamplingDriver
