import MatchingPTAS.SamplingCompleteLedger
import MatchingPTAS.TrainingRun
import MatchingPTAS.TrainingHistory

/-! The tape describes the actual candidate lists, the intermediate graph of
the third window, and the final suffix of the one-pass acquisition driver. -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration LocalPatterns
variable {n m : ℕ}

structure TraceInput (n m : ℕ) where
  cfg : Config n
  H : Finset (Edge n)
  xs : List (Edge n)
  code : Edge n ↪ Fin m
  pair : ℕ → Fin m → Option Bool
  third : ℕ → Fin m → Option Bool

namespace TraceInput
variable (y : TraceInput n m)

def cur := trace y.cfg y.H y.xs y.code y.pair y.third
def batch := batches y.cfg y.H y.xs y.code y.pair y.third
def R (i : ℕ) := (y.cur i).unread.toFinset
def input (N : ℕ) : Input n := ⟨y.batch,(y.cur N).unread⟩
def postGraph (i : ℕ) := internalEdges (beforeThird (y.cur i).unread y.code (y.pair i)).toFinset
  (postLoad y.cfg i (y.cur i).arrays (y.batch i))

theorem arrays (i : ℕ) : (y.cur i).arrays=run y.cfg y.batch i := trace_state _ _ _ _ _ _ _

theorem live (N i : ℕ) (hi : i≤N) :
    stage y.cfg N (y.input N) y.R i = TrainingTest.liveGraph i (y.cur i) := by
  rw [stage_causal _ _ _ _ _ hi]
  change internalEdges (y.R i) (active (run y.cfg y.batch i) i)=internalEdges (y.R i) (active (y.cur i).arrays i)
  rw [y.arrays]

theorem shrinking : Antitone y.R := by
  apply antitone_nat_of_succ_le; intro i e he
  obtain ⟨h,_⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
  exact List.mem_toFinset.mpr (List.mem_filter.mp h).1

theorem simple (h : y.xs.Nodup) (i : ℕ) : (y.cur i).unread.Nodup :=
  trace_simple _ _ h _ _ _ i

theorem simple_second (h : y.xs.Nodup) (i : ℕ) : (y.batch i).second.Nodup :=
  (y.simple h i).filter _

theorem simple_third (h : y.xs.Nodup) (i : ℕ) : (y.batch i).third.Nodup :=
  ((y.simple h i).filter _).filter _

theorem candidate (N i : ℕ) (hi : i≤N) :
    internalEdges (y.batch i).second.toFinset (active (run y.cfg y.batch i) i) =
      stageCandidate (stage y.cfg N (y.input N) y.R i) y.code (y.pair i) := by
  rw [y.live N i hi,←y.arrays]
  let u := y.cur i
  change internalEdges ((u.unread.filter (fun e=>decide (y.pair i (y.code e)=some false))).toFinset) (active u.arrays i) =
    stageCandidate (internalEdges u.unread.toFinset (active u.arrays i)) y.code (y.pair i)
  ext e
  simp only [stageCandidate,internalEdges,Finset.mem_filter,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  tauto

/-- Every physical third-window label comes from the post-load graph, itself
a subgraph of the original active candidate graph for this stage. -/
theorem third_subsets (N i : ℕ) (hi : i≤N) :
    thirdGraph y.cfg y.batch i ⊆ y.postGraph i ∧ y.postGraph i ⊆ stage y.cfg N (y.input N) y.R i := by
  constructor
  · intro e he
    obtain ⟨h,hl,hh⟩ := mem_filter.mp he
    apply mem_filter.mpr
    rw [y.arrays]
    exact ⟨List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1,hl,hh⟩
  · rw [y.live N i hi]
    intro e he; obtain ⟨h,hl,hh⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1,(mem_filter.mp hl).1,(mem_filter.mp hh).1⟩

end TraceInput
end MatchingPTAS.Acquisition
