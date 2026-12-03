import MatchingPTAS.ResourceSerialRoot
import MatchingPTAS.ResourceSerialUnits
import MatchingPTAS.CausalProgramRecipe

namespace MatchingPTAS.Resources.Serial
open CausalCall LocalPatterns QFormula

variable {O I W : ℕ} {τ : ℚ}

noncomputable def installedKernel (p : ProgramRecipe O I W τ) (j : Fin p.K) (i : ℕ) :=
  let u:=coords (startSlot (priceSlots W τ) j)
  let v:=coords j
  let geo:=p.geometry u.1 u.2.1
  {p.kernel v.1 v.2.1 v.2.2 with a:=1,d:=geo.inverseRate i,candidate:=geo.fraction i,increment:=geo.size i}

noncomputable def rootAllowance (P : Polynomial ℚ) (g : ScoreKernel) := Classical.choose (root_circuit P g.inner g.common)

theorem allowance_pos (P : Polynomial ℚ) (g : ScoreKernel) : 0<rootAllowance P g :=
  (Classical.choose_spec (root_circuit P g.inner g.common)).1

noncomputable def installedBits {n cap a} (ids : n≤2^a) (p : ProgramRecipe O I W τ)
    (j : Fin p.K) (i : ℕ) (s : Frame n p.K cap p.B) (rows : List (Record n)) (x : Fin n) (B u z w l : ℕ) :=
  let g:=installedKernel p j i
  let cb:=answerCircuit ids W B u z (p.recipes j) CausalCall.inputUnits s.colors s.censors s.boxes rows x
  rootCircuit ids g rows x w l cb

theorem installed_bits {n cap a} (ids : n≤2^a) (p : ProgramRecipe O I W τ)
    (j : Fin p.K) (i : ℕ) (s : Frame n p.K cap p.B) (rows : List (Record n)) (x : Fin n) (B u z w l : ℕ)
    (P : Polynomial ℚ) (G : GraphInput n) (ints : WeightBlocks.IntegerInput G W)
    (seen : ∀q∈retained (fun j : Fin p.K=>s.boxes[j.val]),q∈G.records)
    (caps : rows.length≤cap) (readable : ∀e∈rows,recordBound B e)
    (banks : ∀j : Fin p.K,∀e∈s.boxes[j.val].rows,recordBound B e) :
    let g:=installedKernel p j i
    let r:=p.recipes j
    let D:=g.support
    (∀q≤D,rootPolynomial g q=P.eval (q:ℚ)) →
    (∀q∈tableLeaves (rootPolynomial g) D,bounded l (wire (.lit q))) →
    D<2^z → n<2^z → r.newCutoff+1<2^z → r.oldCutoff+1<2^z → r.seedLimit+1<2^z →
    D*W<2^u →
    (∀q≤r.iterations,max r.priceLimit ((D+1)*(r.priceLimit+1)*(r.common^2)^q)<2^u) →
    cap<2^w → 1≤g.d → g.d<2^w → (cap+1)^D*(rootAllowance P g*g.d^D)<2^w →
    let out:=installedBits ids p j i s rows x B u z w l
    g.increment*((out.1:ℚ)/g.common/g.candidate)=(p.code (cap:=cap) inputUnits).score
      s.colors s.censors s.boxes j i rows x ∧
    out.2≤rootGates n cap a g.radius D l (callbackGates r n cap a B D u z) w := by
  intro g r D poly constants sf nf nc oc sc weight grid capFit low high prec out
  let cb:=answerCircuit ids W B u z r inputUnits s.colors s.censors s.boxes rows x
  let wanted:=priceAnswer r inputUnits s.colors s.censors s.boxes rows x
  have unitBound:=known_units_bound G W ints (fun j : Fin p.K=>s.boxes[j.val]) seen
  have proof (T : Finset (Edge n)) (sz : T.card≤D) : (cb T).result=wanted T ∧ (cb T).gates≤callbackGates r n cap a B D u z:=
    answer_circuit ids W B u z D r inputUnits s.colors s.censors s.boxes rows x T sz sf nf nc oc sc caps readable banks
       unitBound (by rfl) weight grid
  have root:=(Classical.choose_spec (root_circuit P g.inner g.common)).2 ids g rows x w l _ cb wanted
    ⟨rfl,rfl,rfl⟩ poly constants (fun T t=>(proof T t).1) (fun T t=>(proof T t).2) caps capFit low high prec
  exact root

end MatchingPTAS.Resources.Serial
