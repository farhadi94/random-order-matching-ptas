import MatchingPTAS.ResourceSerialCommonInit
import MatchingPTAS.ResourceSerialCutTable
import MatchingPTAS.ResourceSerialMachineModel

namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap v out : ℕ} {τ : ℚ} {a:ProgramRecipe O I W τ}

/-- All runtime-dependent ROM entries, public cutoffs and the common
denominator are constructed by the physical word routines for the
very same register machine. Only its fixed geometric literals and
three size bounds are needed. -/
theorem installed_public_words (m:RegisterMachine a n cap out v) (P:Record n→Prop) (A H:ℕ)
    (model:m.Model P A H) {sz M} (T:ℕ) (data:GeometryData a.spec sz M) (pos:0<v)
    (stages:∀j,(a.spec j).stages≤T*v) (width:m.S=T*v)
    (cpos:∀j,0<(installedKernel a j 0).common)
    (grid:val m.one=(gridFactors a.spec (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2)
      (a.code (n:=n) (cap:=cap) m.units).group).prod) :
    let code:=a.code (n:=n) (cap:=cap) m.units
    let ker:=fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2
    let gs:=a.spec
    let group:=code.group
    let total:=factorFold (storedFactor gs ker group T v data out) (configuredFactors gs group) (fromNat out 1)
    (total.result=m.one) ∧
    (∀j i,(compiledCut gs T v data m.one (group j) i).result=m.limit j i) ∧
    (∀(j:Fin a.K) (field:Bool),
       HEq (buildRateBank gs T v data (group j) (m.rateWidth+1) field).result
         (rom3 (w:=wordBits (m.S+1)) (o:=m.rateWidth+1)
         (fun s l h=>let rate:=voteRate (code.prefixRates j) s l h
                     if field then rate.num.toNat else rate.den))) :=by
  intro code ker gs group total
  have p:0<(gridFactors gs ker group).prod:=grid ▸ model.positive
  have room:(gridFactors gs ker group).prod<2^out:=grid ▸ val_lt m.one
  have init:=initialized_grid gs ker group T v data out stages pos cpos p room
  have vote:=initialized_votes gs T v data stages pos (m.rateWidth+1)
  refine ⟨word_value_injective _ (init.1.trans grid.symm),?_,?_⟩
  · intro j i;exact (compiled_cut gs T v data stages pos m.one (group j) i (m.limit j i) (model.cuts j i)).1
  · intro j field;rw [width];exact heq_of_eq (vote.1 (group j) field)

end MatchingPTAS.Resources.Serial
