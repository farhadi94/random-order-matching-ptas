import MatchingPTAS.ResourceSerialScoredChild

namespace MatchingPTAS.Resources.Serial
open CausalCall WeightBlocks UnknownLength
variable {n b : ℕ} {τ : ℚ}

theorem physical_fair_child (b : ℕ) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Q : ℕ,∃time resident : Polynomial ℕ,∀ n h guard N retry,0<n→Q≤guard→N≤n^2→
    ∀extra : Polynomial ℕ,
    let Λ:=logBudget n h
    let E:=t.fairLabeled I n h guard N retry inputUnits
    let S:=n*resident.eval Λ
    let peak:=S+n*extra.eval Λ+wordBits (retry+1)+1
    ∃start : PMF (MeteredChild E.core.State),∃step : E.core.State→Record n→PMF (MeteredChild E.core.State),
       RoutedChild (b:=b) E (fun _=>S) start step S (time.eval (n+Λ+retry+1)) peak ∧
       Nonempty (AllocatedChild (t.program I n scoreDen) n (t.capacity I n) b Λ N retry S peak (guard*Λ^2) start step):=by
  obtain ⟨Q,_,time,stored,_,ready⟩:=scored_fair_child b t I
  refine ⟨Q,time,stored,?_⟩
  intro n h guard N retry hn hg hN extra
  obtain ⟨init,advance,law,setup,_⟩:=ready n h guard N retry hn hg hN extra
  exact ⟨init,advance,law,⟨setup⟩⟩

theorem uniform_fair_child (b : ℕ) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Q : ℕ,∃time resident : Polynomial ℕ,∀ n h guard N retry,0<n→Q≤guard→N≤n^2→
    ∀extra : Polynomial ℕ,
    let Λ:=logBudget n h
    let E:=t.fairLabeled I n h guard N retry inputUnits
    let S:=n*resident.eval Λ
    let peak:=S+n*extra.eval Λ+wordBits (retry+1)+1
    ∃start : PMF (MeteredChild E.core.State),∃step : E.core.State→Record n→PMF (MeteredChild E.core.State),
       RoutedChild (b:=b) E (fun _=>S) start step S (time.eval (n+Λ+retry+1)) peak:=by
  obtain ⟨Q,time,stored,cert⟩:=physical_fair_child b t I
  refine ⟨Q,time,stored,?_⟩
  intro n h guard N retry hn hg hN extra
  obtain ⟨init,advance,law,_⟩:=cert n h guard N retry hn hg hN extra
  exact ⟨init,advance,law⟩

end MatchingPTAS.Resources.Serial
