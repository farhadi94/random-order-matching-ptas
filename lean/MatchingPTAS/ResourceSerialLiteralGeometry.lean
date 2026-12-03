import MatchingPTAS.CausalGeometryConstants

namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {W : ℕ} {τ : ℚ}

theorem same_geometry (t : TuningInput W τ) (I n : ℕ) (den) (j : Fin (t.program I 0 den).K) :
    let g:=(t.program I n den).spec j
    let f:=(t.program I 0 den).spec j
    g.base=f.base ∧ g.ratio=f.ratio ∧ g.sizeNumerator=f.sizeNumerator ∧ g.initial=f.initial ∧ g.exponent=f.exponent := by
  intro g f
  simp only [g,f,ProgramRecipe.spec,TuningInput.program]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The finite base/ratio/amount dictionary is chosen once, at n=0.
No public advice or scale representative varies with the input size. -/
def literalGeometry (t : TuningInput W τ) (I n : ℕ) (den) {s M}
    (d : GeometryData (t.program I 0 den).spec s M) : GeometryData (t.program I n den).spec s M where
  base:=d.base
  ratio:=d.ratio
  numerator:=d.numerator
  baseEq j:=(same_geometry t I n den j).1.trans (d.baseEq j)
  ratioEq j:=(same_geometry t I n den j).2.1.trans (d.ratioEq j)
  numeratorEq j:=(same_geometry t I n den j).2.2.1.trans (d.numeratorEq j)
  baseSize:=d.baseSize
  ratioSize:=d.ratioSize
  numeratorSize:=d.numeratorSize
  initialSize j:= (same_geometry t I n den j).2.2.2.1 ▸ d.initialSize j
  orderPos j:=(same_geometry t I n den j).2.2.2.2 ▸ d.orderPos j
  orderSize j:=(same_geometry t I n den j).2.2.2.2 ▸ d.orderSize j

end MatchingPTAS.Resources.Serial
