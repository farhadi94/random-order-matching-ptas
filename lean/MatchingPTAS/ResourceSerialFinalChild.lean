import MatchingPTAS.ResourceSerialScoredChild

/-! The formal child used by the horizon bank. Its peak allocation
covers the installed scorer and the live physical controller together. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall WeightBlocks UnknownLength
variable {τ : ℚ}

theorem certified_fair_child_layout (b : ℕ) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Q : ℕ,∃layout : ScoreLayout t I,∃time resident temporary : Polynomial ℕ,∀K n h guard N retry,
    0<n → Q≤guard → N≤n^2 → retry≤K*logBudget n h →
    let Λ:=logBudget n h
    let E:=t.fairLabeled I n h guard N retry inputUnits
    let S:=n*resident.eval Λ
    let actual:=S+n*temporary.eval Λ+wordBits (retry+1)+1
    let limit:=n*(resident+temporary+Polynomial.C K*Polynomial.X+2).eval Λ
    ∃start : PMF (MeteredChild E.core.State),∃step : E.core.State→Record n→PMF (MeteredChild E.core.State),
      RoutedChild (b:=b) E (fun _=>S) start step S (time.eval (n+Λ+retry+1)) limit ∧
      ∃setup : AllocatedChild (t.program I n scoreDen) n (t.capacity I n) b Λ N retry S actual (guard*Λ^2) start step,
        ∃engine : ScoreCertificate setup.machine (n*temporary.eval Λ),layout.Installed engine:=by
  obtain ⟨Q,layout,time,stored,tmp,ready⟩:=scored_fair_child b t I
  refine ⟨Q,layout,time,stored,tmp,?_⟩
  intro K n h guard N retry hn hg hN tries Λ E S actual limit
  obtain ⟨start,step,r,setup,scored⟩:=ready n h guard N retry hn hg hN tmp
  have fits : actual≤limit:=by
    have counter:=CopyShape.bounded_wordBits (retry+1)
    have q : retry≤K*Λ:=tries
    have low : K*Λ+2≤n*(K*Λ+2):=by
      calc _=1*(K*Λ+2):=by simp
           _≤_:=Nat.mul_le_mul_right _ hn
    have delta : wordBits (retry+1)+1≤n*(K*Λ+2):=by omega
    simpa [actual,S,limit,Nat.mul_add,Nat.add_assoc] using Nat.add_le_add_left delta (n*stored.eval Λ+n*tmp.eval Λ)
  refine ⟨start,step,⟨r.starts,?_,r.stored,?_⟩,setup,scored⟩
  · intro z hz;have f:=r.startCost z hz;exact ⟨f.1,f.2.1,f.2.2.trans fits⟩
  · intro G ints xs count source s reached x valid
    obtain ⟨law,cost⟩:=r.receives G ints xs count source s reached x valid
    exact ⟨law,fun z hz=>let f:=cost z hz;⟨f.1,f.2.1,f.2.2.trans fits⟩⟩

theorem certified_fair_child (b : ℕ) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Q : ℕ,∃time resident temporary : Polynomial ℕ,∀K n h guard N retry,
    0<n → Q≤guard → N≤n^2 → retry≤K*logBudget n h →
    let Λ:=logBudget n h
    let E:=t.fairLabeled I n h guard N retry inputUnits
    let S:=n*resident.eval Λ
    let actual:=S+n*temporary.eval Λ+wordBits (retry+1)+1
    let limit:=n*(resident+temporary+Polynomial.C K*Polynomial.X+2).eval Λ
    ∃start : PMF (MeteredChild E.core.State),∃step : E.core.State→Record n→PMF (MeteredChild E.core.State),
      RoutedChild (b:=b) E (fun _=>S) start step S (time.eval (n+Λ+retry+1)) limit ∧
      ∃setup : AllocatedChild (t.program I n scoreDen) n (t.capacity I n) b Λ N retry S actual (guard*Λ^2) start step,
        Nonempty (ScoreCertificate setup.machine (n*temporary.eval Λ)):=by
  obtain ⟨Q,_,time,stored,tmp,ready⟩:=certified_fair_child_layout b t I
  refine ⟨Q,time,stored,tmp,?_⟩
  intro K n h guard N retry hn hg hN tries
  obtain ⟨start,step,law,setup,engine,_⟩:=ready K n h guard N retry hn hg hN tries
  exact ⟨start,step,law,setup,⟨engine⟩⟩

end MatchingPTAS.Resources.Serial
