import MatchingPTAS.ResourceSerialTuplePeak
import MatchingPTAS.ResourceSerialConfiguredBill

namespace MatchingPTAS.Resources.Serial
open CausalCall QFormula
variable {O I W n cap v : ℕ} {τ : ℚ}

/-- A single suspended tuple of the installed score, on original records
and any legitimately retained reference frame, has the same result as
the installed circuit and the physical workspace metered by tuple_peak. -/
theorem installed_peak (ids:n≤2^v) (p:ProgramRecipe O I W τ) (B u z w l E : ℕ)
    (menu:WidthMenu p n cap v B u z w l E) (G:GraphInput n) (ints:WeightBlocks.IntegerInput G W)
    (s:Frame n p.K cap p.B) (source:AllRows (GoodLabel G B) s) (j:Fin p.K) (i:ℕ)
    (rows:List (Record n)) (fit:rows.length≤cap) (bits:∀x∈rows,recordBound B x) (x:Fin n)
    (es:List (Edge n)) (localSize:es.length≤cap) (h:ℕ) (idx:Fin (es.length^h))
    (grade:h≤(installedKernel p j i).support) (address:idx.val<2^w) :
    let g:=installedKernel p j i;let D:=g.support;let r:=p.recipes j
    let test:=callbackSpaceRun ids W B u z r inputUnits s.colors s.censors s.boxes rows x
    let old:=answerCircuit ids W B u z r inputUnits s.colors s.censors s.boxes rows x
    let run:=cachedPosition ids es D g.inner g.common l h (rootPolynomial g) test (fromNat w g.d) idx
    let expected:=position es D g.inner g.common l h (rootPolynomial g) old (fromNat w g.d) idx
    let H:=originalCallbackSpace r n cap v B D u z
    run.result=expected.result ∧ run.gates≤positionGates cap D l H w D+lookupBudget D v:=by
  intro g D r test old run expected H
  obtain ⟨_,lits,sf,nf,nc,oc,sc,wf,gf,cw,_,_,_,_⟩:=menu.ok j i
  have small:=localSize.trans_lt cw
  have sourceWeight:=known_units_bound G W ints (fun j:Fin p.K=>s.boxes[j.val]) (actual_retained G B s source)
  have cb (T : Finset (Edge n)) (sz:T.card≤D) : (test T).gates≤H:=
    (callback_space_run ids W B u z D r inputUnits s.colors s.censors s.boxes rows x T sz sf nf nc oc sc
      fit bits (fun j e he=>((source j).1 e he).2) sourceWeight (by rfl) wf gf).2
  have paid:=tuple_peak ids es D g.inner g.common l H h (rootPolynomial g) test (fromNat w g.d) idx grade small address cb lits
  have eq:= (cached_position ids es D g.inner g.common l h (rootPolynomial g) test (fromNat w g.d) idx grade small address).1
  refine ⟨eq.trans ?_,paid.trans ?_⟩
  · cases flag:(tupleCheck (w:=w) idx).2.1 <;>
      simp only [expected,position,flag,Bool.false_eq_true,ite_false,ite_true,integerTerm,queryTable,test,old,callback_space_result]
  · unfold positionGates;gcongr

end MatchingPTAS.Resources.Serial
