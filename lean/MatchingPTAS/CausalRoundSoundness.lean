import MatchingPTAS.CausalTerminalSeries
import MatchingPTAS.CausalProgramRoundRisk

/-! Outside the numerical failure events, an actual small terminal archive
meets every analytic hypothesis of the outer and inner round arguments.
Only the rank and size conclusions of the prospective price certificates
and survival of the physical frame are needed separately. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Improvement Resources PriceRound OuterCut EndpointSample LocalPatterns UnknownLength
open scoped Classical
variable {W : ℕ} {τ : ℚ}

set_option maxHeartbeats 1400000 in
theorem TuningInput.sound_rounds (t : TuningInput W τ) (n cap m : ℕ) (G : GraphInput n)
    (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (unit : Record n→ℕ) (id : Edge n↪Fin m)
    (P : Finset (Edge n)) (feas : Feasible G.edges P) (best : ∀Q,Feasible G.edges Q→Q.card≤P.card) :
    let I:=t.rounds
    let a:=t.fixed n
    let c:=a.code (cap:=cap) unit
    let M:=optimumMatching G.edges (fun e=>(w e:ℚ))
    let D:=stageMax a.schedule
    let p:=masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id D
    ∀z∈p.support,∀f,z.2.current=some f→
    (∀o : Fin (outerRounds t.gain),∀s : Fin (I+1),
      (prefixGraph f.boxes (epoch o s*priceSlots W τ)).card≤t.innerFactor I o (s.val-1)*P.card) →
    (∀j,z∉t.roundFault n cap m G w unit P.card j) →
    let read:=fullSample c a.obs G P.card z.2
    read.stopped=false ∧ ∀o : Fin (outerRounds t.gain),
      let s:=read.series (D:=priceSlots W τ) w bounds o.val
      CoreBounds s I (τ:ℝ) (t.moment o) (t.tolerance (t.moment o)) read.scale M read.prefixEdges ∧
        outerReady G.edges s.H s.seed M w (read.samples o.val).χ t.ε t.gain := by
  intro I a c M D p z hz f live sparse no read
  obtain ⟨go,frame,boxes⟩:=master_live_frame c _ D id G a.schedule a.obs P.card z hz f live
  have eq:=master_projection c (physicalColors n a.seedTime) shapeGuard a.schedule G id a.obs P.card
  have actual : read∈(a.lawGuard unit shapeGuard G P.card).support:=by
    rw [←show (p.map (fun v=>fullSample c a.obs G P.card v.2))=a.lawGuard unit shapeGuard G P.card from eq]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  have lower:=scale_benchmark G w (fun e he=>(bounds e he).1) P feas best
  have loss : mass w (M∩read.prefixEdges)≤(τ:ℝ)*opt G.edges w:=le_of_not_gt (no (.inl ()))
  refine ⟨go,?_⟩
  intro o s
  let u:=t.outerAt I o
  let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
  let H:=prefixGraph f.boxes g.val
  let X:=coveredVertices (edgeSet (journalMarks c g z.2))
  have data:=t.read_outer_series I n cap scoreDen G w bounds unit o P.card z.2
  have hH : s.H=H:=data.1.trans (congrArg (fun v:Frame n a.K cap a.B=>prefixGraph v.boxes g.val) frame)
  have mask : s.X=X:=data.2.1
  have rad : s.R=u.seedTime*(u.seedLimit+1)+1:=data.2.2.1
  have seed : s.seed=seedOutput (trim (clear X H) u.degree) w u.seedLimit ∅ (read.samples o.val).zs:=by
    have idH : prefixGraph read.finalFrame.boxes g.val=H:=congrArg (fun v:Frame n a.K cap a.B=>prefixGraph v.boxes g.val) frame
    exact data.2.2.2.trans (congrArg (fun A=>seedOutput (trim (clear X A) u.degree) w u.seedLimit ∅ (read.samples o.val).zs) idH)
  have room (j:Fin (I+1)) :
      ((prefixGraph f.boxes (ProgramRecipe.first (W:=W) (τ:=τ) o j).val).card:ℝ)≤
        ((t.innerFactor I o (j.val-1)+1:ℕ):ℝ)*P.card := by
    have v:=sparse o j
    have before : (ProgramRecipe.first (W:=W) (τ:=τ) o j).val=epoch o j*priceSlots W τ:=by simp [ProgramRecipe.first,groupID,slotID]
    rw [before];exact_mod_cast v.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have small : (H.card:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*P.card:=room 0
  have moment : ballCost (clear X H) (u.seedTime*(u.seedLimit+1)+1+2)≤u.moment*P.card:=by
    by_contra! fail
    exact no (.inr (.inl o)) ⟨f,live,boxes,small,fail⟩
  have ready : outerReady G.edges H (seedOutput (trim (clear X H) u.degree) w u.seedLimit ∅ (read.samples o.val).zs)
      M w (read.samples o.val).χ t.ε t.gain := by
    by_contra fail
    exact no (.inr (.inr (.inl o))) ⟨f,live,boxes,small,fail⟩
  have clock:=a.clock_fields G w bounds unit shapeGuard P.card read actual o
  have scale : read.scale=P.card:=clock.1
  refine ⟨⟨by rw [scale];exact ⟨by positivity,lower.2.2⟩,clock.2,loss,?_,?_⟩,by rwa [hH,seed]⟩
  · change ballCost (clear s.X s.H) (s.R+2)≤u.moment*read.scale
    rwa [hH,mask,rad,scale]
  · intro v hv
    let i : Fin I:=⟨v,hv⟩
    let gi:=ProgramRecipe.first (W:=W) (τ:=τ) o i.succ
    let K:=prefixGraph f.boxes gi.val
    let inMark:=edgeSet (journalMarks c gi z.2)
    have d:=t.read_inner_series I n cap scoreDen G w bounds unit o i P.card z.2
    have idK : prefixGraph read.finalFrame.boxes gi.val=K:=congrArg (fun a:Frame n a.K cap a.B=>prefixGraph a.boxes gi.val) frame
    have Z : s.Z v=EligibilityStability.removed K inMark (t.innerAt I o i).degree:=
      d.2.trans (congrArg (fun A=>EligibilityStability.removed A inMark (t.innerAt I o i).degree) idK)
    rw [Z,scale]
    by_contra! fail
    exact no (.inr (.inr (.inr (o,i)))) ⟨f,live,boxes,room i.succ,fail⟩

end MatchingPTAS.CausalCall
