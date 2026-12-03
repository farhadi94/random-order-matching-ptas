import MatchingPTAS.ResourceSerialInstalledPeak
import MatchingPTAS.ResourceSerialAddressedScore

namespace MatchingPTAS.Resources.Serial
open CausalCall QFormula
variable {O I W n cap v q : ℕ} {τ : ℚ}

/-- The suspended tuple used by addressedScore on a real frame. The
streamed callback yields exactly its output. Every retained gate
from the three public reads and every digit of this tuple are charged
to this very scorer and vertex. -/
theorem addressed_peak (ids:n≤2^v) (p:ProgramRecipe O I W τ) (B u z w l E:ℕ)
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
    let lived:=fun test=>cachedPosition ids es D g.inner g.common l h (rootPolynomial g) test rate.result idx
    let H:=originalCallbackSpace r n cap v B D u z
    (lived compact).result=(lived cb).result ∧
    ((lived compact).gates+(numerator.gates+denominator.gates+rate.gates))≤
      positionGates cap D l H w D+lookupBudget D v+publicReadBill S q w:=by
  intro g D r S cb compact rate numerator denominator lived H
  have room:es.length<2^w:=short.trans_lt (menu.ok j i).2.2.2.2.2.2.2.2.2.1
  obtain ⟨vr,cr⟩:=read_public S i (fun i=>fromNat w (installedKernel p j i).d)
  have word:rate.result=fromNat w g.d:=vr.trans <| congrArg (fromNat w) (inverse_clamp (p.spec (startSlot (priceSlots W τ) j)) i)
  obtain ⟨a,work⟩:=installed_peak ids p B u z w l E menu G ints s source j i rows fit bits x es short h idx grade addr
  have b:=(cached_position ids es D g.inner g.common l h (rootPolynomial g) cb (fromNat w g.d) idx grade room addr).1
  have nfee:=(read_public S i (fun i=>(ratio j i).1)).2
  have dfee:=(read_public S i (fun i=>(ratio j i).2)).2
  have load:numerator.gates+denominator.gates+rate.gates≤publicReadBill S q w:=
    (Nat.add_le_add (Nat.add_le_add nfee dfee) cr).trans_eq (by unfold publicReadBill;ring)
  dsimp only [lived];rw [word]
  exact ⟨a.trans b.symm,Nat.add_le_add work load⟩

end MatchingPTAS.Resources.Serial
