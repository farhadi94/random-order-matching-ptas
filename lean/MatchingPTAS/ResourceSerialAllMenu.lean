import MatchingPTAS.ResourceSerialFixedMenu
import MatchingPTAS.ResourceSerialMenuTime
import MatchingPTAS.ResourceSerialPayErasure

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

def WidthMenu.enlarge {O I W n cap a B u z w l H U} {τ : ℚ} {p : ProgramRecipe O I W τ}
    (menu : WidthMenu p n cap a B u z w l H) (large:H≤U) : WidthMenu p n cap a B u z w l U where
  poly:=menu.poly
  ok:=by
    intro j i
    obtain ⟨f,b,d,nf,nc,oc,sc,weight,r,room,lo,hi,prec,gates⟩:=menu.ok j i
    exact ⟨f,b,d,nf,nc,oc,sc,weight,r,room,lo,hi,prec,gates.trans large⟩

theorem configured_polynomial {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) :
    ∃L U Z Y : ℕ,∃P : Polynomial ℕ,∀n B h,0<n→
      let a:=t.program I n scoreDen
      let cap:=t.capacity I n
      let Λ:=logBudget n h
      let z:=Z+Λ+1
      let w:=Y*(Λ+1)
      let x:=n+cap+Λ+B+z+w
      Nonempty (WidthMenu a n cap Λ B U z w L (P.eval x)) := by
  obtain ⟨L,U,Z,Y,bounded⟩:=configured_menu t I
  let p:=t.program I 0 scoreDen
  let ker:=fun j : Fin p.K=>installedKernel p j 0
  obtain ⟨P,work⟩:=all_roots_polynomial p.recipes (fun j=>(ker j).radius) (fun j=>(ker j).support) L U
  refine ⟨L,U,Z,Y,P,?_⟩
  intro n B h hn a cap Λ z w x
  obtain ⟨m⟩:=bounded n B h hn
  refine ⟨m.enlarge ?_⟩
  exact work n cap Λ B z w x (by dsimp[x];omega) (by dsimp[x];omega) (by dsimp[x];omega)
    (by dsimp[x];omega) (by dsimp[x];omega) (by dsimp[x];omega)

end MatchingPTAS.Resources.Serial
