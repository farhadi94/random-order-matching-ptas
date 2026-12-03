import MatchingPTAS.ResourceView
import MatchingPTAS.ImprovementSeedRadius

/-! # Executable local matching-rule evaluation on an archived physical edge list

Only endpoints and bits on the separately computed graph view are queried.
The code never enumerates the ambient collection of all vertex colorings,
vertices, edge subsets, or connected components.
-/
namespace MatchingPTAS.Resources
open Improvement LocalPatterns
variable {n : ℕ}

theorem explored_eq_ball (E : Finset (Edge n)) (v : Fin n) (r : ℕ) : explored E v r = ball E v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext u
    rw [explored,growOne,ih,Finset.mem_biUnion,mem_ball_succ]
    constructor
    · rintro ⟨x,hx,near⟩
      rcases mem_closedNeighborhood.mp near with rfl | h
      · exact .inl hx
      · exact .inr ⟨x,hx,h⟩
    · rintro (hu|⟨x,hx,hs⟩)
      · exact ⟨u,hu,mem_closedNeighborhood.mpr (.inl rfl)⟩
      · exact ⟨x,hx,mem_closedNeighborhood.mpr (.inr hs)⟩

def activeEdges (es : List (Edge n)) (z : Fin n→Bool) : List (Edge n) :=
  es.filter (fun e => z e.lo && z e.hi)

theorem activeEdges_eq (es : List (Edge n)) (z : Fin n→Bool) :
    (activeEdges es z).toFinset = inducedEdges es.toFinset (Finset.univ.filter (fun u=>z u=true)) := by
  ext e;simp [activeEdges,inducedEdges]

/-- On a stored graph, query the one possible selected component containing the
specified endpoint, scan the prior matching for an edge leaving it, and if
eligible inspect all local masks using the executable canonical optimizer. -/
def edgeAnswer (es : List (Edge n)) (M : Finset (Edge n)) (w : Edge n→ℕ) (z : Fin n→Bool)
    (L : ℕ) (e : Edge n) : Bool :=
  let s := layers (activeEdges es z) e.lo L
  if s.card≤L ∧ s.filter (fun u => z u=true) = s ∧ M.filter (fun f => f.lo∈s ↔ f.hi∈s) = M then
    decide (e∈localOpt (inducedEdges es.toFinset s) w)
  else decide (e∈M)

theorem edgeAnswer_eq (es : List (Edge n)) (M : Finset (Edge n)) (w : Edge n→ℕ) (z : Fin n→Bool)
    (L : ℕ) (e : Edge n) :
    edgeAnswer es M w z L e=true ↔ e∈seedRound es.toFinset M w L z := by
  classical
  rw [edgeAnswer,layers_eq,activeEdges_eq,←explored_eq_ball]
  let sel := Finset.univ.filter (fun v => z v=true)
  let s := explored (inducedEdges es.toFinset sel) e.lo L
  have bit : (s.filter (fun u => z u=true) = s) ↔ s ⊆ sel := by
    rw [Finset.filter_eq_self];simp [sel,Finset.subset_iff]
  have boundary : (M.filter (fun f => f.lo∈s ↔ f.hi∈s) = M) ↔ ∀ f∈M,f.lo∈s ↔ f.hi∈s := Finset.filter_eq_self
  refine Iff.trans ?_ (seedRound_edge_local es.toFinset M w z L e).symm
  change (if s.card≤L ∧ s.filter (fun u => z u=true) = s ∧ M.filter (fun f => f.lo∈s ↔ f.hi∈s) = M
    then decide (e∈localOpt (inducedEdges es.toFinset s) w) else decide (e∈M)) = true ↔ edgeChoice es.toFinset M w e L sel s
  unfold edgeChoice ready localBest
  split_ifs <;> simp_all

/-- Reuse one scratch component across the queries for all edges of the view. -/
def sparseRound (es : List (Edge n)) (M : Finset (Edge n)) (w : Edge n→ℕ) (z : Fin n→Bool) (L : ℕ) :=
  (es.filter (edgeAnswer es M w z L)).toFinset

theorem sparseRound_eq (es : List (Edge n)) (M : Finset (Edge n)) (w : Edge n→ℕ) (z : Fin n→Bool)
    (L : ℕ) (fe : Feasible es.toFinset M) : sparseRound es M w z L=seedRound es.toFinset M w L z := by
  ext e
  simp only [sparseRound,List.mem_toFinset,List.mem_filter,edgeAnswer_eq]
  exact and_iff_right_of_imp (fun h => List.mem_toFinset.mp ((seedRound_feasible_mono w L fe z).1.1 h))

def sparseOutput (es : List (Edge n)) (w : Edge n→ℕ) (L : ℕ) (M : Finset (Edge n)) :
    List (Fin n→Bool) → Finset (Edge n)
  | [] => M
  | z::zs => sparseOutput es w L (sparseRound es M w z L) zs

theorem sparseOutput_eq (es : List (Edge n)) (w : Edge n→ℕ) (L : ℕ) (M : Finset (Edge n))
    (fe : Feasible es.toFinset M) (zs : List (Fin n→Bool)) :
    sparseOutput es w L M zs = seedOutput es.toFinset w L M zs := by
  induction zs generalizing M with
  | nil => rfl
  | cons z zs ih =>
    rw [sparseOutput,sparseRound_eq es M w z L fe,seedOutput]
    exact ih _ (seedRound_feasible_mono w L fe z).1

/-- Complete implementation of an endpoint query: read its bounded graph view,
then simulate the finite number of rounds entirely on that local array. -/
def sparseQuery (es : List (Edge n)) (w : Edge n→ℕ) (zs : List (Fin n→Bool))
    (L : ℕ) (v : Fin n) (e : Edge n) : Bool :=
  let localRows := readView es v (zs.length*(L+1)+1)
  decide (e∈sparseOutput localRows w L ∅ zs)

theorem sparseQuery_correct (es : List (Edge n)) (w : Edge n→ℕ) (zs : List (Fin n→Bool))
    (L : ℕ) (v : Fin n) (e : Edge n) (inc : e.Incident v) :
    sparseQuery es w zs L v e=true ↔ e∈seedOutput es.toFinset w L ∅ zs := by
  unfold sparseQuery
  rw [decide_eq_true_eq,sparseOutput_eq _ _ _ _ ⟨Finset.empty_subset _,isMatching_empty⟩,readView_eq]
  exact (seedOutput_view es.toFinset w zs L v e inc).symm

end MatchingPTAS.Resources
