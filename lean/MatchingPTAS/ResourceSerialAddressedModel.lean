import MatchingPTAS.ResourceSerialAddressedScore
import MatchingPTAS.ResourceSerialCacheBudget

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset
variable {O I W n cap v q out : ℕ} {τ:ℚ} {a:ProgramRecipe O I W τ}

noncomputable def RegisterMachine.usingTables (m:RegisterMachine a n cap out v) (B u z w l:ℕ)
    (ratio:Fin a.K→ℕ→Word q×Word q) :=
  {m with score:=addressedScore m.ids a B u z w l m.one ratio}

theorem RegisterMachine.addressed_model (m:RegisterMachine a n cap out v) (B u z w l U S:ℕ)
    (ratio:Fin a.K→ℕ→Word q×Word q) (menu:WidthMenu a n cap v B u z w l U)
    (old:m.score=storedScore m.ids a B u z w l m.one ratio)
    (height:∀j,scoreHeight a j≤S) (clamped:∀j i,ratio j (min i (scoreHeight a j))=ratio j i)
    (P:Record n→Prop) (A H:ℕ) (base:m.Model P A H) :
    let more:=univ.sup (fun j:Fin a.K=>let D:=(installedKernel a j 0).support
      (D+1)*((cap+1)^D*lookupBudget D v))
    (m.usingTables B u z w l ratio).Model P A (H+more+publicReadBill S q w):=by
  intro more
  have cache:=m.cache_model B u z w l U ratio menu old P A H base
  refine ⟨base.positive,base.unitBound,base.stamp,base.link,base.thresholds,base.rates,base.cuts,?_⟩
  intro s source g i good j group prior xs fit live x
  obtain ⟨eq,work⟩:=cache.scores s source g i good j group prior xs fit live x
  obtain ⟨same,bill⟩:=addressed_score m.ids a B u z w l m.one ratio clamped s j i xs x
  refine ⟨(congrArg (loadValue (val m.one)) same).trans eq,bill.trans (Nat.add_le_add work ?_)⟩
  unfold publicReadBill;gcongr;exact height j

end MatchingPTAS.Resources.Serial
