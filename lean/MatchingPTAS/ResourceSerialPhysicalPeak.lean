import MatchingPTAS.ResourceSerialAddressedPeak
import MatchingPTAS.ResourceSerialPhysicalPosition

namespace MatchingPTAS.Resources.Serial
open CausalCall QFormula
variable {O I W n cap v q : ℕ} {τ : ℚ}

theorem physical_peak (ids:n≤2^v) (p:ProgramRecipe O I W τ) (B u z w l E:ℕ)
    (menu:WidthMenu p n cap v B u z w l E) (G:GraphInput n) (ints:WeightBlocks.IntegerInput G W)
    (s:Frame n p.K cap p.B) (source:AllRows (GoodLabel G B) s) (j:Fin p.K) (i:ℕ)
    (ratio:Fin p.K→ℕ→Word q×Word q) (rows:List (Record n)) (fit:rows.length≤cap)
    (bits:∀x∈rows,recordBound B x) (x:Fin n) (es:List (Edge n)) (short:es.length≤cap) (h:ℕ)
    (idx:Fin (es.length^h)) (grade:h≤(installedKernel p j i).support) (addr:idx.val<2^w) :
    let g:=installedKernel p j i;let D:=g.support;let r:=p.recipes j;let S:=scoreHeight p j
    let cb:=answerCircuit ids W B u z r inputUnits s.colors s.censors s.boxes rows x
    let compact:=callbackSpaceRun ids W B u z r inputUnits s.colors s.censors s.boxes rows x
    let rate:=readPublic S i (fun i=>fromNat w (installedKernel p j i).d)
    let numerator:=readPublic S i (fun i=>(ratio j i).1);let denominator:=readPublic S i (fun i=>(ratio j i).2)
    let lived:=fun test=>physicalPosition ids es D g.inner g.common l h (rootPolynomial g) test rate.result idx
    let H:=originalCallbackSpace r n cap v B D u z
    (lived compact).result=(lived cb).result ∧
    ((lived compact).gates+(numerator.gates+denominator.gates+rate.gates))≤
      positionGates cap D l H w D+lookupBudget D v+publicReadBill S q w+templatePositionCost D v l:=by
  intro g D r S cb compact rate numerator denominator lived H
  let prior:=fun test=>cachedPosition ids es D g.inner g.common l h (rootPolynomial g) test rate.result idx
  obtain ⟨eq,cost⟩:=addressed_peak ids p B u z w l E menu G ints s source j i ratio rows fit bits x es short h idx grade addr
  obtain ⟨ec,cc⟩:=physical_position ids es D g.inner g.common l h (rootPolynomial g) compact rate.result idx grade
  have et:=(physical_position ids es D g.inner g.common l h (rootPolynomial g) cb rate.result idx grade).1
  change (prior compact).result=(prior cb).result at eq
  change (prior compact).gates+(numerator.gates+denominator.gates+rate.gates)≤
    positionGates cap D l H w D+lookupBudget D v+publicReadBill S q w at cost
  change (lived compact).gates≤(prior compact).gates+templatePositionCost D v l at cc
  exact ⟨ec.trans (eq.trans et.symm),by omega⟩

end MatchingPTAS.Resources.Serial
