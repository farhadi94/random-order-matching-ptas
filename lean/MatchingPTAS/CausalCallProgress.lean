import MatchingPTAS.CausalCallExtend
import MatchingPTAS.EligibilityProgress
import MatchingPTAS.PriceRoundIteration

/-! Connect the frozen per-test rules to the weighted potential: only the
public side and weight comparisons enter the record routing predicate.
The endpoint tests are properties of the graph against which a
single sampling guarantee is evaluated. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PriceRound Resources UnknownLength
open scoped Classical
variable {n k cap : ℕ}

def publicTest (a : RoundData n) (τ : ℝ) (p : Test a.W τ) (e : Edge n) : Bool :=
  decide (a.side e.lo ≠ a.side e.hi ∧ threshold a.W τ p.1+threshold a.W τ p.2+4*τ ≤ a.wr e)

def vertexTest (a : RoundData n) (τ : ℝ) (p : Test a.W τ) (z : Fin n → ℝ) (v : Fin n) : Bool :=
  decide (v∈a.F' ∧ z v ≤ threshold a.W τ (if a.side v then p.1 else p.2))

def keepVertices (B : Finset (Edge n)) (F : Fin n → Bool) : Finset (Edge n) :=
  B.filter (fun e => F e.lo && F e.hi)

theorem separate_test (a : RoundData n) (τ : ℝ) (p : Test a.W τ) (z : Fin n → ℝ) :
    testGraph a τ p z=keepVertices (a.J.filter (fun e => publicTest a τ p e)) (vertexTest a τ p z) := by
  ext e
  cases hl : a.side e.lo <;> cases hr : a.side e.hi <;>
    simp [testGraph,keepVertices,publicTest,vertexTest,RoundData.candidates,select,Pass,
      BipartiteDual.row,BipartiteDual.col,hl,hr] <;> tauto

theorem missed_in_prefix (a : RoundData n) (Q P early : Finset (Edge n))
    (outside : Q \ a.K ⊆ P) (coverage : Q ⊆ a.K ∪ (a.J ∪ early)) :
    mass a.w Q ≤ mass a.w (Q ∩ (a.K ∪ a.J))+mass a.w (P∩early) := by
  let A := Q ∩ (a.K ∪ a.J)
  have sub : Q \ A ⊆ P∩early := by
    intro e he
    obtain ⟨hq,hn⟩ := mem_sdiff.mp he
    have nm : e∉a.K∪a.J := fun h => hn (mem_inter.mpr ⟨hq,h⟩)
    have nk : e∉a.K := fun h => nm (mem_union_left _ h)
    have nj : e∉a.J := fun h => nm (mem_union_right _ h)
    exact mem_inter.mpr ⟨outside (mem_sdiff.mpr ⟨hq,nk⟩),
      (mem_union.mp (coverage hq)).elim (fun h => (nk h).elim)
        (fun h => (mem_union.mp h).resolve_left nj)⟩
  have incr := sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => Nat.cast_nonneg (a.w e) (α:=ℝ))
  have sh := sum_sdiff (show A ⊆ Q from inter_subset_left) (f := fun e => (a.w e:ℝ))
  unfold mass
  linarith

/-- Each physical acquisition merely promises a matching in the actual
newly stored records in its slot and on its own eligible vertices.
Other slots may use correlated clocks or matchings. -/
theorem capture_from_slots (a : RoundData n) (τ β r : ℝ) (ht : 0<τ) (hb : 0≤β)
    (hr : r≤a.omega) (z : Fin n → ℝ)
    (slots : Test a.W τ → Finset (Record n))
    (physical : ∀ p,edgeSet (slots p) ⊆ a.Kplus)
    (source : ∀ p,edgeSet (slots p) ⊆ a.J.filter (fun e => publicTest a τ p e))
    (single : ∀ p,
      β*(optimumWeight (keepVertices (a.J.filter (fun e => publicTest a τ p e)) (vertexTest a τ p z)) (fun _=>1):ℝ) ≤
      (optimumWeight (keepVertices (edgeSet (slots p)) (vertexTest a τ p z)) (fun _=>1):ℝ)+
        (β*a.mu τ/4)*r) : a.Capture τ β z := by
  apply capture_of_test_optima a τ β r ht hb hr z
  intro p
  rw [separate_test]
  let F := vertexTest a τ p z
  let U := edgeSet (slots p)
  let J := a.J.filter (fun e => publicTest a τ p e)
  have sub : keepVertices U F ⊆ keepVertices J F ∩ a.Kplus := by
    intro e he
    obtain ⟨hU,hf⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨source p hU,hf⟩,physical p hU⟩
  let N := optimumMatching (keepVertices U F) (fun _ => 1)
  have hf := (optimumMatching_spec (keepVertices U F) (fun _ => 1)).1
  have hN : Feasible (keepVertices J F ∩ a.Kplus) N := ⟨hf.1.trans sub,hf.2⟩
  have hbound := (optimumMatching_spec _ (fun _ => (1:ℚ))).2 N hN
  have grow : (optimumWeight (keepVertices U F) (fun _ => 1):ℝ) ≤
      (optimumWeight (keepVertices J F ∩ a.Kplus) (fun _ => 1):ℝ) :=
    (Rat.cast_le (K:=ℝ)).2 hbound
  exact (single p).trans (add_le_add grow (le_refl _))

theorem original_prefix_mass (G : GraphInput n) (w : Edge n → ℕ) (P : Finset (Edge n))
    (early : Finset (Record n)) (sub : early ⊆ G.records)
    (valid : ∀ e∈G.edges,G.w e=(w e:ℚ)) :
    mass w (P∩edgeSet early)=∑ x∈early,recordWeight P x := by
  rw [recordWeight_sum G P early sub,←weight_cast]
  congr 1
  unfold weight
  apply sum_congr rfl
  intro e he
  have heG : e∈edgeSet G.records := image_mono Record.edge sub (mem_inter.mp he).2
  rw [edgeSet_records] at heG
  exact (valid e heG).symm

open EligibilityStability Price LocalPatterns

/-- End-to-end deterministic progress on the physical slot and prefix
events. The old clock moment may be shared by all later tests. -/
theorem physical_price_round (W : ℕ) (hW : 0 < W) (τ β C : ℝ) (hτ : 0 < τ)
    (hτ' : τ ≤ 1/32) (hb : 0 < β) (hC : 0 ≤ C) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ degree : ℕ, ∃ T : ℕ, ∀ {n : ℕ}
      (G H K J Kplus D : Finset (Edge n)) (X : Finset (Fin n))
      (R d : ℕ) (rule : Fin n → Finset (Edge n) → Bool) (side : Fin n → Bool)
      (w : Edge n → ℕ) (weights : ∀ e ∈ G, 1 ≤ w e ∧ w e ≤ W)
      (hH : H ⊆ K) (grow : K ⊆ Kplus) (stored : Kplus ⊆ G) (suffix : J ⊆ G) (fresh : Disjoint K J)
      (r : ℝ) (hr : 0 ≤ r) (hscale : r ≤ opt G w),
      let Z := removed K D degree
      let a := realize G H K J Kplus X Z R d rule side w W hW weights grow stored suffix fresh
      let m := 4*τ/W
      let k := 1/τ
      let s := 1/(m+k*degree)
      (Z.card:ℝ) ≤ ξ*r →
      ((∑ v, ((ball (clear X H) v (R+2)).card-1)^2 : ℕ):ℝ) ≤ C*r →
      ∀ Q P early, Feasible (select a.G a.F a.side) Q →
      Q \ K ⊆ P → Q ⊆ K ∪ (J ∪ early) → mass w (P ∩ early) ≤ τ*a.omega →
      ∀ slots : Test W τ → Finset (Record n),
      (∀ p,edgeSet (slots p) ⊆ Kplus) →
      (∀ p,edgeSet (slots p) ⊆ J.filter (fun e => publicTest a τ p e)) →
      let z := priceIterates a.view a.wr W s m k T
      (∀ p, β*(optimumWeight (keepVertices (J.filter (fun e => publicTest a τ p e)) (vertexTest a τ p z)) (fun _=>1):ℝ) ≤
        (optimumWeight (keepVertices (edgeSet (slots p)) (vertexTest a τ p z)) (fun _=>1):ℝ)+(β*a.mu τ/4)*r) →
      opt a.old w + 32*τ*a.omega ≤ mass w Q →
      potential a.old a.wr m k W (by positivity) + (roundGain W τ β/2)*a.omega ≤
        potential a.newGraph a.wr m k W (by positivity) := by
  obtain ⟨ξ,hξ,per⟩ := fresh_round_progress W hW τ β C hτ hτ' hb hC
  refine ⟨ξ,hξ,?_⟩
  intro degree
  obtain ⟨T,run⟩ := per degree
  refine ⟨T,?_⟩
  intro n G H K J Kplus D X R d rule side w weights old grow stored suffix fresh r hr hscale
  dsimp only
  intro small moment Q P early feasible out covered loss slots phys source capture gap
  let a := realize G H K J Kplus X (removed K D degree) R d rule side w W hW weights grow stored suffix fresh
  have miss := (missed_in_prefix a Q P early out covered).trans (add_le_add (le_refl _) loss)
  apply run G H K J Kplus D X R d rule side w weights old grow stored suffix fresh r hr hscale
    small moment Q feasible miss _ gap
  exact capture_from_slots a τ β r hτ hb.le hscale _ slots phys source capture

end MatchingPTAS.CausalCall
