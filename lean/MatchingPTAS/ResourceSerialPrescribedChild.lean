import MatchingPTAS.ResourceSerialUniformChild

namespace MatchingPTAS.Resources.Serial
open CausalCall WeightBlocks UnknownLength
variable {τ : ℚ}

/-- The usual logarithmic retry cap gives a near-linear peak independent
of the stream horizon. The same resident and work polynomials apply to
every admissible cap. -/
theorem prescribed_fair_child (b : ℕ) (t : TuningInput (b^b) τ) (I K : ℕ) (extra : Polynomial ℕ) :
    ∃Q : ℕ,∃time resident peak : Polynomial ℕ,∀n h guard N retry,0<n→Q≤guard→N≤n^2→
    retry≤K*logBudget n h→let Λ:=logBudget n h;let E:=t.fairLabeled I n h guard N retry inputUnits
    ∃start : PMF (MeteredChild E.core.State),∃step : E.core.State→Record n→PMF (MeteredChild E.core.State),
      RoutedChild (b:=b) E (fun _=>n*resident.eval Λ) start step (n*resident.eval Λ)
        (time.eval (n+Λ+retry+1)) (n*peak.eval Λ):=by
  obtain ⟨Q,time,stored,result⟩:=uniform_fair_child b t I
  let peak:=stored+extra+Polynomial.C K*Polynomial.X+2
  refine ⟨Q,time,stored,peak,?_⟩
  intro n h guard N retry hn prec horizon tries Λ E
  obtain ⟨start,step,r⟩:=result n h guard N retry hn prec horizon extra
  have lim : n*stored.eval Λ+n*extra.eval Λ+wordBits (retry+1)+1≤n*peak.eval Λ:=by
    have count:=CopyShape.bounded_wordBits (retry+1)
    have low : K*Λ+2≤n*(K*Λ+2):=by
      calc _ = 1*(K*Λ+2):=by simp
           _≤_:=Nat.mul_le_mul_right _ hn
    have h : retry≤K*Λ:=tries
    have top : wordBits (retry+1)+1≤n*(K*Λ+2):=by omega
    simpa [peak,Nat.mul_add,Nat.add_assoc] using Nat.add_le_add_left top (n*stored.eval Λ+n*extra.eval Λ)
  refine ⟨start,step,r.starts,?_,r.stored,?_⟩
  · intro z hz;have g:=r.startCost z hz; exact ⟨g.1,g.2.1,g.2.2.trans lim⟩
  · intro G ints xs next src z hz x good
    have g:=r.receives G ints xs next src z hz x good
    refine ⟨g.1,?_⟩
    intro y hy;have d:=g.2 y hy;exact ⟨d.1,d.2.1,d.2.2.trans lim⟩

end MatchingPTAS.Resources.Serial
