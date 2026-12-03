import MatchingPTAS.ImprovementSeedRound

/-! # The tie-broken optimum reads only weights of edges inside the component -/
namespace MatchingPTAS.Improvement
variable {n : ℕ}

theorem localBest_congr {B B' : Finset (Edge n)} {s : Finset (Fin n)}
    (w w' : Edge n → ℕ) (graph : inducedEdges B s = inducedEdges B' s)
    (same : ∀e∈inducedEdges B s, w e = w' e) :
    localBest B w s = localBest B' w' s := by
  exact (Resources.localOpt_congr (inducedEdges B s) w w' same).trans
    (congrArg (fun E => Resources.localOpt E w') graph)

end MatchingPTAS.Improvement
