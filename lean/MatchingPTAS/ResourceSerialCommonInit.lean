import MatchingPTAS.ResourceSerialStartupBound
import MatchingPTAS.ResourceSerialGridProduct

namespace MatchingPTAS.Resources.Serial

def storedFactor {k} (gs:Fin k→Geometry) (ker:Fin k→ScoreKernel) (group:Fin k→Fin k)
    {s M} (H Λ:ℕ) (data:GeometryData gs s M) (out:ℕ) (z:Fin k×ℕ) :=
  let inc:=computedIncrement gs H Λ data (group z.1) z.2
  let norm:=normalizeWords inc.result.1 inc.result.2
  let product:=shortProduct (resizeWord out norm.result.2) (fromNat out (ker z.1).common)
  WithGates.mk product.result (inc.gates+norm.gates+product.gates)

/-- Build the actual denominator supplied to all numerical cells; an
individual normalized factor fits because it divides the full product.
The public solver needs no divisibility oracle. -/
theorem initialized_grid {k} (gs:Fin k→Geometry) (ker:Fin k→ScoreKernel) (group:Fin k→Fin k)
    {s M} (H Λ:ℕ) (data:GeometryData gs s M) (out:ℕ) (hs:∀j,(gs j).stages≤H*Λ) (p:0<Λ)
    (common:∀j,0<(ker j).common) (pos:0<(gridFactors gs ker group).prod)
    (space:(gridFactors gs ker group).prod<2^out) :
    let a:=(s+s*(H+1)*M+2)*Λ
    let q:=(2*(s+s*(H+1)*M+1)+1)*Λ
    let core:=stageMakeCost H M Λ a q+((2*q+1)*(6*q+q*(6*(q+1)))+2*(q*(6*(q+1))))+out*(10*(out+out))
    let engine:=factorFold (storedFactor gs ker group H Λ data out) (configuredFactors gs group) (fromNat out 1)
    val engine.result=(gridFactors gs ker group).prod ∧ engine.gates≤k*(H*Λ)*(core+out*(10*(out+out))) :=by
  intro a q core engine
  apply actual_grid_product gs ker group (storedFactor gs ker group H Λ data out) core common space _ (H*Λ) (fun j=>hs (group j))
  intro j i early
  let g:=gs (group j)
  let c:=(ker j).common
  let inc:=computedIncrement gs H Λ data (group j) i
  let N:=normalizeWords inc.result.1 inc.result.2
  have all:=computed_increment gs H Λ data hs p (group j) i
  have ev: ratioWord inc.result=g.size i:=all.1
  obtain ⟨_,d,work⟩:=normalize_words inc.result.1 inc.result.2 all.2.1
  have den:val N.result.2=(g.size i).den:=d.trans (congrArg Rat.den ev)
  have fit: (g.size i).den*c<2^out:=(Nat.le_of_dvd pos (factor_dvd (factor_mem gs ker group j i early))).trans_lt space
  have dc: (g.size i).den<2^out:=(Nat.le_mul_of_pos_right _ (common j)).trans_lt fit
  have cc:c<2^out:=(Nat.le_mul_of_pos_left _ (Rat.den_pos _)).trans_lt fit
  have vd:val (resizeWord out N.result.2)=(g.size i).den:=(resize_word _ _ (by rwa [den])).trans den
  have vc:=fromNat_val out c cc
  obtain ⟨value,gate⟩:=short_product (resizeWord out N.result.2) (fromNat out c) (by rwa [vd,vc])
  exact ⟨value.trans (by rw [vd,vc]),Nat.add_le_add (Nat.add_le_add all.2.2 work) gate⟩

end MatchingPTAS.Resources.Serial
