import MatchingPTAS.CausalProgramExecution

/-! The routing and integer score of a price slot inspect only the cut
and local seed rows of its own outer round. A prefix of previously drawn
color blocks fixes both functions before a new block is sampled. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n cap O I W : ℕ} {τ : ℚ}
namespace ProgramRecipe
variable (a : ProgramRecipe O I W τ)

def colorMatch (χ ψ : Vector (Finset (Fin n)) a.B) (o : Fin O) :=
  cutBit χ (a.cut o)=cutBit ψ (a.cut o) ∧ (a.bits o).map (markSide χ)=(a.bits o).map (markSide ψ)

theorem pack_prior (start later : List (ColorBlock n)) (o : Fin O) (prev : o.val<start.length) :
    a.colorMatch (packColorRows a.seedTime start) (packColorRows a.seedTime (start++later)) o := by
  have same (j : Fin (a.seedTime o+1)) : cutBit (packColorRows a.seedTime start) (colorSlot a.seedTime o j)=
      cutBit (packColorRows a.seedTime (start++later)) (colorSlot a.seedTime o j) := by
    rw [read_color,read_color]
    simp only [blockBit,List.getElem?_append_left prev]
  refine ⟨same _,?_⟩
  unfold bits
  simp only [List.map_map]
  apply List.map_congr_left
  intro j _
  exact same j.castSucc

theorem candidate_colors (unit : Record n→ℕ) (j : Fin a.K) (χ ψ : Vector (Finset (Fin n)) a.B)
    (agree : a.colorMatch χ ψ (coords j).1) :
    (a.code (cap:=cap) unit).candidate χ j=(a.code (cap:=cap) unit).candidate ψ j := by
  funext bits x
  change (!beforeHit _ bits && decide (cutBit χ (a.cut (coords j).1) x.edge.lo≠cutBit χ (a.cut (coords j).1) x.edge.hi ∧ _))=_
  rw [agree.1];rfl

theorem score_colors (unit : Record n→ℕ) (j : Fin a.K) (χ ψ : Vector (Finset (Fin n)) a.B)
    (agree : a.colorMatch χ ψ (coords j).1) (cs : Vector (Finset (Fin n)) a.K)
    (boxes : Vector (Box (Record n) cap) a.K) (i : ℕ) :
    (a.code unit).score χ cs boxes j i=(a.code unit).score ψ cs boxes j i := by
  funext xs v
  have cut : markSide χ (a.recipes j).cut=markSide ψ (a.recipes j).cut:=agree.1
  have seeds : (a.recipes j).seedBits.map (markSide χ)=(a.recipes j).seedBits.map (markSide ψ):=agree.2
  have yes : priceCallback a.recipes unit χ cs boxes j i xs v=priceCallback a.recipes unit ψ cs boxes j i xs v := by
    funext graph
    unfold priceCallback priceAnswer
    rw [cut,seeds]
  unfold code configuredCode withScoring
  dsimp only
  rw [yes]

end ProgramRecipe
end MatchingPTAS.CausalCall
