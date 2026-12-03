import MatchingPTAS.SamplingCalendarDeparture
import MatchingPTAS.SamplingCalendarScore
import MatchingPTAS.SamplingMarkedOrigin
import MatchingPTAS.SamplingFrozenGate

/-! A numbered, tuned test on one immutable original-label ticket table.
This single pathwise equality includes its initial mark, stage replays,
three acquisition windows per stage, final freeze, and unread suffix. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition Concentration LocalPatterns PriceRound OuterCut UnknownLength
open scoped Classical

set_option maxHeartbeats 1300000 in
theorem tuned_calendar {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D r : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let recipe:=a.recipes j
    let Y:=t.innerAt I o i
    let design:=Y.design
    let N:=design.stages n
    ∀(G : GraphInput n)(w : Edge n→ℕ)(unit : Record n→ℕ)(f term : Frame n a.K cap a.B)
      (guard : Frame n a.K cap a.B→Bool)(id : Edge n↪Fin m)(tab : Fin m→EdgeTicket a.K D)
      (s marked mid out : Position n a.K cap a.B)(z : Fin m→Bool),
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    let vote:=promisedVotes c f D id tab
    let H:=edgeSet (CausalCall.tagged f.boxes vote g.val s.2)
    let J:=edgeSet (s.2.filter (fun x=>c.candidate f.colors j (vote x) x))
    ∀apart : Disjoint H J,
    let e:=Labels.fromSets H J apart id
    let zh:=fun v=>z (id (e.marker v))
    let zj:=fun v=>z (id (e.candidate v))
    let prev:=clear f.censors[recipe.oldCensor.val] (edgeSet (CausalCall.tagged f.boxes vote recipe.oldStart s.2))
    let rule:=frozenAnswer recipe w (markSide f.colors recipe.cut) (recipe.seedBits.map (markSide f.colors)) prev
    let X:=design.test e Y.radius Y.degree G.edges r zh rule
    ∀d : X.Tape N 0,
    (∀f',guard f'=true→shapeGuard f'=true) → (∀x∈G.records,unit x=w x.edge) →
    consumed G s → s.1.current=some f → f.scratch[j.val]=.frozen (initial n) →
    marked∈(givenMark c guard D id tab g s z).support →
    mid∈(givenTape X c guard D id tab g N 0 d marked).support →
    out∈(physicalRequests c guard D id tab [(.freeze g N,.boundary)] mid).support →
    out.1.current=some term →
    let A:=(design.data e Y.radius Y.degree G.edges r zj zh rule d).input N
    term.policies[j.val]=some ⟨N,(run X.cfg A.training N).stamp⟩ ∧
    A.suffix.toFinset=edgeSet (out.2.filter (fun x=>c.candidate f.colors j (vote x) x)) ∧
    term.colors=f.colors ∧ term.censors[g.val]=coveredVertices (hits e.marker zh) ∧
    (∀h : Fin a.K,h.val<g.val→term.policies[h.val]=f.policies[h.val]) ∧
    ∀u : Fin m→EdgeTicket a.K D,(∀e h,h.val<g.val→u e h=tab e h) →
      ∀x,c.candidate term.colors j (promisedVotes c term D id u x) x=c.candidate f.colors j (vote x) x := by
  intro a j recipe Y design N G w unit f term guard id tab s marked mid out z c g vote H J apart e zh zj prev rule X d safe weights input on init mark tape freeze done A
  have ctrl:=control_witness c guard D id tab (.freeze g N) mid out freeze
  have op : out.1∈(ticketOps c guard D id tab [.boundary (.freeze g N)] mid.1).support:=by
    simpa only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] using ctrl.2
  have live : mid.1.current≠none:=fun off=>by simpa [done] using stopped_persists c guard D id tab _ _ _ off op
  have startLive:=calendar_live X c guard D id tab g N 0 d marked mid (tape_path X c guard D id tab g N 0 d marked mid tape) live
  have ref (q x) : c.ref g q x=beforeHit g.val q:=rfl
  obtain ⟨base,_,colors,policies,oldCs,kills,tags,H',start⟩:=marked_origin G c guard safe D id tab j s marked f z ref input on init startLive mark apart
  let v0:=promisedVotes c base D X.code tab
  have vs : v0=vote:=by unfold v0 vote promisedVotes;rw [colors,policies];rfl
  have group : g=ProgramRecipe.first o i.succ:=by
    change startSlot (priceSlots W τ) (assigned o i.val I (priceID p))=_
    rw [ProgramRecipe.assigned_eq];exact chronological_groups (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) ..
  have ij : coords j=(o,i.succ,p):=by change coords (assigned ..)=_;rw [ProgramRecipe.assigned_eq,coords_slot]
  have before : recipe.oldCensor=ProgramRecipe.first o (0:Fin (I+1)):=by
    change ProgramRecipe.first (coords j).1 0=_;rw [ij]
  have earlier : recipe.oldCensor≠g:=by
    rw [group,before]
    have h:= (period_order (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) o i (priceID p)).1
    intro eq;exact (ne_of_lt h) (congrArg Fin.val eq)
  have cfg : X.cfg=trainingConfig design.par Y.radius Y.degree
    (frozenAnswer recipe w (markSide base.colors recipe.cut) (recipe.seedBits.map (markSide base.colors))
      (clear base.censors[recipe.oldCensor.val] (edgeSet (CausalCall.tagged base.boxes v0 recipe.oldStart marked.2))))
    (design.level n) (design.size n) (design.degree n):=by
    rw [colors,oldCs _ earlier,vs,tags];rfl
  have acc:=tuned_calendar_score t I n cap m o i p G w unit base v0 marked.2 X cfg weights
  have access:=calendar_departure X G c j guard safe D tab base marked.2 N d marked mid out (e.unread zj) term
    ref (by change e.H zh=clear base.censors[g.val] (edgeSet (CausalCall.tagged base.boxes v0 g.val marked.2));rw [vs];exact H') acc
    (by change Aligned G c j v0 base marked.2 marked ⟨initial n,e.unread zj⟩;rw [vs];exact start) tape freeze done
  have sameColors:=access.2.2.1.trans colors
  have oldRules (h : Fin a.K) (prior : h.val<g.val) : term.policies[h.val]=f.policies[h.val] := by
    have before : (c.group h).val≤h.val:=Nat.div_mul_le_self ..
    have ne : c.group h≠g:=fun eq=>by rw [eq] at before;omega
    exact (access.2.2.2.2 h ne).trans (congrArg (fun ps : Vector (Option (Departure n)) a.K=>ps[h.val]) policies)
  refine ⟨access.1,?_,sameColors,?_,oldRules,?_⟩
  · have suf : A.suffix.toFinset=edgeSet (out.2.filter (fun x=>c.candidate base.colors j (v0 x) x)):=access.2.1
    rw [colors,vs] at suf;exact suf
  · rw [access.2.2.2.1];exact kills
  · intro u older;exact frozen_gate a unit j f term id u tab sameColors oldRules older

end MatchingPTAS.CausalCall
