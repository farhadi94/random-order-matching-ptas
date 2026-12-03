import MatchingPTAS.ResourceSerialCacheScore
import MatchingPTAS.ResourceSerialMachineLayout

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset
variable {O I W n cap v out q : ℕ} {τ : ℚ} {a:ProgramRecipe O I W τ}

noncomputable def RegisterMachine.withCache (m : RegisterMachine a n cap out v) (B u z w l:ℕ)
    (ratio:Fin a.K→ℕ→Word q×Word q) :=
  {m with score:=scannedScore m.ids a B u z w l m.one ratio}

theorem RegisterMachine.cache_model (m:RegisterMachine a n cap out v) (B u z w l U : ℕ)
    (ratio:Fin a.K→ℕ→Word q×Word q) (menu:WidthMenu a n cap v B u z w l U)
    (old:m.score=storedScore m.ids a B u z w l m.one ratio) (P:Record n→Prop) (A H:ℕ) (base:m.Model P A H) :
    let extra:=fun j:Fin a.K=>let D:=(installedKernel a j 0).support
      (D+1)*((cap+1)^D*lookupBudget D v)
    (m.withCache B u z w l ratio).Model P A (H+univ.sup extra):=by
  intro extra
  refine ⟨base.positive,base.unitBound,base.stamp,base.link,base.thresholds,base.rates,base.cuts,?_⟩
  intro s source g i good j group prior xs fit live x
  obtain ⟨eq,fee⟩:=base.scores s source g i good j group prior xs fit live x
  rw [old] at eq fee
  obtain ⟨same,work⟩:=scanned_score m.ids a B u z w l U menu m.one ratio s j i xs x fit
  exact ⟨(congrArg (loadValue (val m.one)) same).trans eq,work.trans (Nat.add_le_add fee (le_sup (f:=extra) (mem_univ j)))⟩

end MatchingPTAS.Resources.Serial
