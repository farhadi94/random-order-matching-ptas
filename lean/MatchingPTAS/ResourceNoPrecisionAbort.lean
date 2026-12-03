import MatchingPTAS.ResourceGuardEnvelope
import MatchingPTAS.ResourceNumeratorBound

/-! # The physical quadratic-log precision guard has zero failure probability
relative to the actual archive and scratch caps, for every allowed subprogram. -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

theorem no_precision_abort (code : CopyCode n k cap b) (g : Fin k→Geometry) (ker : Fin k→ScoreKernel)
    (root : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool)
    (R H Λ : ℕ) (pΛ : 0<Λ)
    (length : ∀j,(g (code.group j)).stages≤H*Λ)
    (values : ∀j i,i<(g (code.group j)).stages → let x:=g (code.group j); let E:=2^(R*Λ)
      0<(ker j).common ∧ (ker j).common≤E ∧ (x.size i).den≤E ∧ (x.size i).num.natAbs≤E ∧
        0<x.inverseRate i ∧ x.inverseRate i≤E)
    (nums : ∀j i,i<(g (code.group j)).stages → ∀(v : Fin n) (rows : List (Record n)),rows.length≤cap →
      ∀f,(physicalNumerator (ker j) ((g (code.group j)).inverseRate i) rows v f).natAbs≤2^(R*Λ))
    (χ : PMF (Vector (Finset (Fin n)) b))
    (ops : List (Op (Window k) (Record n)))
    (program : ∀op∈ops,match op with | .boundary window=>allowedGeom g (2^(R*Λ)) window | .arrival ..=>True)
    (count : (ops.map clockCost).sum≤2^(R*Λ)) :
    let cfg:=configuredCode code g ker root
    let exact:=copyProgram cfg χ (frameGuard (numericalWidth k H R Λ))
    let structural:=copyProgram cfg χ shapeGuard
    evalOps exact exact.start ops = evalOps structural structural.start ops := by
  intro cfg x y
  let E:=2^(R*Λ)
  let Δ:=(gridFactors g ker code.group).prod
  let A:=E*E*E*Δ
  let w:=numericalWidth k H R Λ
  have sz:=factor_budget code g ker R H Λ length (fun j i hi=>by
    have ok:=values j i hi;exact ⟨ok.1,ok.2.1,ok.2.2.1⟩)
  have pd : 0<Δ := sz.1
  have budget:=numerical_budget k H R Λ pΛ Δ sz.2
  have per : ∀o∈ops,safeOp cfg Δ A E o := by
    intro o ho;cases o with
    | arrival _ _=>trivial
    | boundary z=>exact actual_permitted code g ker root E (fun j i hi=>by
        have ok:=values j i hi;exact ⟨ok.1,ok.2.2.2.2.1,ok.2.2.2.1,ok.2.2.2.2.2⟩) nums pd z (program _ ho)
  have ub : 0+(ops.map clockCost).sum*A<2^w := by
    rw [zero_add];exact (Nat.mul_le_mul_right A count).trans_lt budget.2.2.2.1
  have rot : (0:ℕ)<2^w := by positivity
  have first (c : Vector (Finset (Fin n)) b) :
      frameGuard w (emptyFrame (k:=k) (cap:=cap) c)=shapeGuard (emptyFrame c) :=
    guard_same _ (grid_empty (D:=Δ) (A:=A) (U:=0) (S:=E) c) pd budget.2.1 budget.2.2.1 rot budget.2.2.2.2
  have init : x.start=y.start := by
    change χ.map _=χ.map _
    congr 1
    funext c
    dsimp only
    rw [first c]
  have hq : ∀t∈y.start.support,optionGrid Δ A 0 E t := by
    intro t ht
    obtain ⟨c,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp ht
    change optionGrid Δ A 0 E (if shapeGuard (emptyFrame (k:=k) (cap:=cap) c) then some (emptyFrame c) else none)
    split
    · exact grid_empty _
    · trivial
  rw [init]
  exact precision_guard_law cfg χ ops per y.start hq pd budget.1 budget.2.1 budget.2.2.1 budget.2.2.2.2 ub

end MatchingPTAS.Resources
