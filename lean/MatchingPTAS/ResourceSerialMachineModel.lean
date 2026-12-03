import MatchingPTAS.ResourceSerialStoredScore
import MatchingPTAS.ResourceSerialOperation

namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap v out q : ℕ} {τ : ℚ}

noncomputable def installedMachine (a : ProgramRecipe O I W τ) (ids : n≤2^v)
    (B C S rate count clock guard u z w l : ℕ) (one : Word out)
    (short : a.K*cap<2^count) (room : cap<2^count)
    (scale : Fin a.K→ℕ→Word q×Word q) (cuts : Fin a.K→ℕ→Word out) : RegisterMachine a n cap out v where
  ids:=ids
  B:=B
  C:=C
  S:=S
  rateWidth:=rate
  countWidth:=count
  clockWidth:=clock
  guardWidth:=guard
  short:=short
  capFits:=room
  one:=one
  units:=inputUnits
  score:=storedScore ids a B u z w l one scale
  limit:=cuts

theorem installed_machine (a : ProgramRecipe O I W τ) (ids : n≤2^v)
    (B C S rate count clock guard u z w l H : ℕ) (menu : WidthMenu a n cap v B u z w l H) (one : Word out)
    (short : a.K*cap<2^count) (room : cap<2^count)
    (scale : Fin a.K→ℕ→Word q×Word q) (cuts : Fin a.K→ℕ→Word out)
    (A : ℕ) (pos : 0<val one) (unitRoom : val one≤A) (inRange:A<2^out) (stageRoom:S<2^clock)
    (toll:∀j,(a.toll j).num.natAbs<2^C ∧ (a.toll j).den<2^C)
    (rates : Bounds (a.code (n:=n) (cap:=cap) inputUnits) rate)
    (scaleEq : ∀j i,let g:=installedKernel a j i;let c:=scale j i
      0<val c.2 ∧ g.increment/(g.common:ℚ)/g.candidate=(val c.1:ℚ)/(val c.2:ℚ))
    (cutEq : ∀j i,(val (cuts j i):ℤ)=⌊(val one:ℚ)*(a.code (n:=n) (cap:=cap) inputUnits).degreeLimit j i⌋)
    (G : GraphInput n) (ints : WeightBlocks.IntegerInput G W) :
    let m:=installedMachine a ids B C S rate count clock guard u z w l one short room scale cuts
    let extra:=Finset.univ.sup (fun k : Fin a.K=>gridCost (installedKernel a k 0).support w q out)
    m.Model (GoodLabel G B) A (H+extra) := by
  intro m extra
  exact ⟨pos,unitRoom,stageRoom,fun _ h=>h.2,toll,rates,cutEq,
    stored_score ids a B u z w l H menu one scale A S inRange pos scaleEq G ints⟩

end MatchingPTAS.Resources.Serial
