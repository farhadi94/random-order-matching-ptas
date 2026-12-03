import MatchingPTAS.CausalConditionalKernel
import MatchingPTAS.CausalFrameLift

/-! On a zero-probability observation a continuation may return a stopped
frame. This provides the support implication even for impossible hash
vectors, as required by the fully quantified acquisition lemma. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open scoped Classical

def completedContinuation {A S : Type} (p : PMF A) (k : A→PMF S) (fallback : S) (a : A) : PMF S :=
  if a∈p.support then k a else PMF.pure fallback

theorem complete_law {A S : Type} (p : PMF A) (k : A→PMF S) (fallback : S) :
    p.bind (completedContinuation p k fallback)=p.bind k := by
  apply PMF.ext;intro s
  rw [PMF.bind_apply,PMF.bind_apply];apply tsum_congr;intro a
  by_cases yes : a∈p.support
  · simp [completedContinuation,yes]
  · rw [(p.apply_eq_zero_iff _).mpr yes];simp

theorem complete_live {A : Type} {n k cap b : ℕ} {G : GraphInput n}
    (p : PMF A) (next : A→PMF (SampledRun n k cap b G)) (aux : TraceExtras n)
    (a : A) (run : SampledRun n k cap b G) (yes : run∈(completedContinuation p next (liftFrame G none aux) a).support)
    (live : run.stopped=false) : a∈p.support ∧ run∈(next a).support := by
  by_cases sees : a∈p.support
  · exact ⟨sees,by simpa [completedContinuation,sees] using yes⟩
  · have eq : run=liftFrame G none aux:=by simpa [completedContinuation,sees] using yes
    rw [eq] at live
    contradiction

end MatchingPTAS.CausalCall
