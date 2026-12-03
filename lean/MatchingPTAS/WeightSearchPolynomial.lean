import MatchingPTAS.WeightRouterEOFListDecoder
import MatchingPTAS.ResourceSerialPolynomials

/-! For fixed radius and integer weight range, the physical search over
short improvements has polynomial running time in the row and ID counts. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial Resources.Serial.ProbeWires

set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
theorem public_search_time (W L : ℕ) : ∃p : Polynomial ℕ,∀n v r m x, n≤x → v≤x → r≤L → m≤x →
    arrayReturnWork n W v r m ≤ p.eval x := by
  have poly : PolyCost (fun x=>arrayReturnWork x W x L x):=by
    dsimp only [arrayReturnWork,arrayIteration,arrayFindWork,vertexAddressWork,installWork,addressWork,navigationWidth,tapeMemory,localCursorWork,Resources.Serial.cursorWork];polycost
  obtain ⟨p,bound⟩:=poly
  refine ⟨p,?_⟩
  intro n v r m x nx vx radius mx
  apply le_trans _ (bound x)
  have u : indexBits (r^2*W) ≤ indexBits (L^2*W):=by unfold indexBits;gcongr
  dsimp only [arrayReturnWork,arrayIteration,arrayFindWork,vertexAddressWork,installWork,addressWork,navigationWidth,tapeMemory,localCursorWork,Resources.Serial.cursorWork]
  gcongr <;> first | assumption | omega

end MatchingPTAS.WeightBlocks
