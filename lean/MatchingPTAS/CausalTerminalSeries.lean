import MatchingPTAS.CausalNumericalMarks
import MatchingPTAS.CausalTerminalFrame

/-! Reading the terminal comparison data gives exactly the prefix graphs,
censor loss, seed, and ball radius appearing in the numerical tests. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources LocalPatterns PriceRound OuterCut EndpointSample UnknownLength Improvement
open scoped Classical
variable {W : ℕ} {τ : ℚ}

theorem TuningInput.read_outer_series (t : TuningInput W τ) (I n cap : ℕ)
    (den : Polynomial ℚ→ℕ→ℕ) (G : GraphInput n) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
    (unit : Record n→ℕ) (o : Fin (outerRounds t.gain)) (r : ℝ) :
    let a:=t.program I n den
    let c:=a.code (cap:=cap) unit
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    let u:=t.outerAt I o
    ∀h:FullHistory n a.K cap a.B,let out:=fullSample c a.obs G r h
      let s:=out.series (D:=priceSlots W τ) w bounds o.val
      let H:=prefixGraph out.finalFrame.boxes g.val
      let X:=coveredVertices (edgeSet (journalMarks c g h))
      s.H=H ∧ s.X=X ∧ s.R=u.seedTime*(u.seedLimit+1)+1 ∧
        s.seed=seedOutput (trim (clear X H) u.degree) w u.seedLimit ∅ (out.samples o.val).zs := by
  intro a c g u h out s H X
  have index : (⟨o.val%outerRounds t.gain,Nat.mod_lt _ a.nonempty⟩:Fin (outerRounds t.gain))=o:=Fin.ext (Nat.mod_eq_of_lt o.isLt)
  have eq : a.obs.outerGroup o.val=g:=congrArg (fun j=>ProgramRecipe.first (W:=W) (τ:=τ) j (0:Fin (I+1))) index
  have bits : a.obs.seedBits o.val=a.bits o:=congrArg a.bits index
  have deg : a.obs.outerDegree o.val=u.degree:=congrArg a.oldDegree index
  have lim : a.obs.seedLength o.val=u.seedLimit:=congrArg a.seedLimit index
  have read:=full_samples c a.obs G r h
  have start : s.H=H:=by change prefixGraph _ (o.val*(I+1)*priceSlots W τ)=prefixGraph _ _;congr 1
  have mask : s.X=X:=by
    change ((fullSample c a.obs G r h).samples o.val).X=_
    rw [read];change coveredVertices (edgeSet (journalMarks c (a.obs.outerGroup o.val) h))=X
    rw [eq]
  have depth : s.L=u.seedLimit:=by
    change ((fullSample c a.obs G r h).samples o.val).L=_
    rw [read];exact lim
  have degree : s.d=u.degree:=by
    change ((fullSample c a.obs G r h).samples o.val).d=_
    rw [read];exact deg
  have count : s.zs.length=u.seedTime:=by
    change ((fullSample c a.obs G r h).samples o.val).zs.length=_
    rw [read];change ((a.obs.seedBits o.val).map _).length=_
    rw [List.length_map,bits];simp [ProgramRecipe.bits,a,TuningInput.program,u]
  refine ⟨start,mask,by rw [InnerSeries.R,count,depth],?_⟩
  change seedOutput (trim (clear s.X s.H) s.d) w s.L ∅ s.zs=_
  rw [mask,start,degree,depth];rfl

theorem TuningInput.read_inner_series (t : TuningInput W τ) (I n cap : ℕ)
    (den : Polynomial ℚ→ℕ→ℕ) (G : GraphInput n) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
    (unit : Record n→ℕ) (o : Fin (outerRounds t.gain)) (i : Fin I) (r : ℝ) :
    let a:=t.program I n den
    let c:=a.code (cap:=cap) unit
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o i.succ
    let u:=t.innerAt I o i
    ∀h:FullHistory n a.K cap a.B,let out:=fullSample c a.obs G r h
      let s:=out.series (D:=priceSlots W τ) w bounds o.val
      let K:=prefixGraph out.finalFrame.boxes g.val
      s.K i.val=K ∧ s.Z i.val=EligibilityStability.removed K (edgeSet (journalMarks c g h)) u.degree := by
  intro a c g u h out s K
  have indices:=a.observations o i
  have graph : s.K i.val=K:=by
    change prefixGraph _ ((o.val*(I+1)+(i.val+1))*priceSlots W τ)=prefixGraph _ _
    congr 1
  have read:=full_samples c a.obs G r h
  have mark : s.sample i.val=edgeSet (journalMarks c g h):=by
    change ((fullSample c a.obs G r h).samples o.val).markers i.val=_
    rw [read];change edgeSet (journalMarks c (a.obs.innerGroup o.val i.val) h)=_
    rw [indices.2.1]
  have degree : s.degree i.val=u.degree:=by
    change ((fullSample c a.obs G r h).samples o.val).degrees i.val=_
    rw [read];change a.obs.innerDegree o.val i.val=_
    rw [indices.2.2.2.2.2.2];rfl
  exact ⟨graph,by rw [InnerSeries.Z,graph,mark,degree]⟩

end MatchingPTAS.CausalCall
