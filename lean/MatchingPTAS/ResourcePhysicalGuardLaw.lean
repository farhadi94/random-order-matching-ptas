import MatchingPTAS.ResourceGuardConstants
import MatchingPTAS.ResourceTraceBudget

/-! # No loss of output probability from the precision guard on actual quotas -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

theorem boundary_mem {J X : Type} (plan : List (J×ℕ)) (xs : List X) {j : J}
    (h : Op.boundary j∈blockTrace plan xs) : j∈plan.map Prod.fst := by
  induction plan generalizing xs with
  | nil=>simp [blockTrace] at h
  | cons cmd rest ih=>
    obtain ⟨w,t⟩:=cmd
    simp [blockTrace] at h
    rcases h with eq|next
    · simpa [eq]
    · apply List.mem_cons_of_mem _ (ih (xs.drop t) _)
      apply next.resolve_left
      intro hit
      have bad := (List.take_sublist t (xs.map (Op.arrival (some w)))).subset hit
      obtain ⟨_,_,eq⟩:=List.mem_map.mp bad
      cases eq

theorem physical_precision_law (code : CopyCode n k cap b) (g : Fin k→Geometry) (ker : Fin k→ScoreKernel)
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
    (ss : List (Window k×Request)) (xs : List (Record n))
    (program : ∀z∈ss,allowedGeom g (2^(R*Λ)) z.1) (count : xs.length≤2^(R*Λ)) :
    let cfg:=configuredCode code g ker root
    let guarded:=quotaMachine (copyProgram cfg χ (frameGuard (numericalWidth k H R Λ))) (drawPlan xs.length ss)
    let structural:=quotaMachine (copyProgram cfg χ shapeGuard) (drawPlan xs.length ss)
    (guarded.read guarded.start xs).bind guarded.finish=(structural.read structural.start xs).bind structural.finish := by
  intro cfg x y
  let pw:=copyProgram cfg χ (frameGuard (numericalWidth k H R Λ))
  let ps:=copyProgram cfg χ shapeGuard
  rw [quota_clock_output pw ss xs,quota_clock_output ps ss xs]
  rw [←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport _)
  funext plan inLaw
  let ops:=blockTrace plan xs
  have windows:=(drawnPlan_spec ss xs.length plan inLaw).1
  have per : ∀o∈ops,match o with
      | Op.boundary window=>allowedGeom g (2^(R*Λ)) window
      | Op.arrival ..=>True := by
    intro o ho;cases o with
    | arrival _ _=>trivial
    | boundary j=>
      have ins:=windows ▸ boundary_mem plan xs ho
      obtain ⟨z,hz,eq⟩:=List.mem_map.mp ins
      exact eq ▸ program z hz
  have len : (ops.map clockCost).sum=xs.length := by
    have costs : (clockCost : Op (Window k) (Record n)→ℕ)=Op.cost 1 0 := by funext o;cases o <;> rfl
    rw [costs];simpa only [Nat.mul_one,Nat.mul_zero,Nat.add_zero] using trace_cost plan xs 1 0
  have eq:=no_precision_abort code g ker root R H Λ pΛ length values nums χ ops per (len ▸ count)
  change (evalOps pw pw.start ops).bind pw.finish = (evalOps ps ps.start ops).bind ps.finish
  change evalOps pw pw.start ops=evalOps ps ps.start ops at eq
  rw [eq];rfl

end MatchingPTAS.Resources
