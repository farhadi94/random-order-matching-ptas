import MatchingPTAS.SamplingTunedCalendar
import MatchingPTAS.CausalFreezeLedger
import MatchingPTAS.CausalProgramExecution

/-! The certificate recorded on an attainable simultaneous freeze is exactly
the cardinality/size certificate of the same marked original-label tape. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition Concentration LocalPatterns PriceRound OuterCut UnknownLength
open scoped Classical
set_option maxHeartbeats 1400000 in
theorem attained_certificate {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D r : ℕ)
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
    ∀col : Fin m→Fin (D+2)→Bool,
    let patched:=patchField tab j col
    let cert:=atFreeze c id patched g j recipe w f term s.2 out.2
    let hash:=fun e=>col (id e) (indexRule D ⟨N,(run X.cfg A.training N).stamp⟩ e)
    cert.candidates=e.J ∧ cert.eligible=e.F Y.radius Y.degree zh rule ∧ cert.selected=rawSelected A hash := by
  intro a j recipe Y design N G w unit f term guard id tab s marked mid out z c g vote H J apart e zh zj prev rule X d safe weights valid entry init mark tape freeze done A col patched cert hash
  have ⟨policy,unread,_,censor,_,gate⟩:=tuned_calendar t I n cap m D r o i p G w unit f term guard id tab
    s marked mid out z apart d safe weights valid entry init mark tape freeze done
  have first : g=ProgramRecipe.first o i.succ:=by
    change startSlot (priceSlots W τ) (assigned o i.val I (priceID p))=_
    rw [ProgramRecipe.assigned_eq];exact chronological_groups (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) ..
  have ij : coords j=(o,i.succ,p):=by change coords (assigned ..)=_;rw [ProgramRecipe.assigned_eq,coords_slot]
  have prevCut : recipe.oldStart<g.val:=by
    rw [first]
    change (ProgramRecipe.first (coords j).1 (0:Fin (I+1))).val<_
    rw [ij]
    exact (period_order (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) o i (priceID p)).1
  have gj : g.val≤j.val:=Nat.div_mul_le_self j.val (priceSlots W τ)
  have prior (e : Fin m) (l : Fin a.K) (lt : l.val<g.val) : patched e l=tab e l:=by
    have ne : l≠j:=by rintro rfl;omega
    simp [patched,patchField,transposeTable,Function.update_of_ne ne]
  have common :=a.causal_candidates (cap:=cap) unit f.colors
  have oldH:=fixed_only_old c D recipe.oldStart f id patched tab s.2 common
      (fun e l h=>prior e l (h.trans prevCut))
  have oldK:=fixed_only_old c D g.val f id patched tab s.2 common prior
  have being:=frozen_gate a unit j f f id patched tab rfl (fun _ _=>rfl) prior
  have rad : acquisitionRadius recipe=Y.radius:=t.price_radius I n scoreDen o i p
  have level : recipe.newCutoff=Y.degree:=by
    change (a.newDegree (coords j).1 (coords j).2.1)=_
    rw [ij]
    change (t.innerAt I o (i.succ.val-1)).degree=_
    rw [Fin.val_succ,Nat.add_sub_cancel]
  have cl : clear term.censors[g.val] H=e.H zh:=by
    rw [censor]
    have labels : univ.image e.marker=H:=Labels.reference_labels H J apart id
    exact (congrArg (clear (coveredVertices (hits e.marker zh))) labels.symm).trans (after_hits e.marker zh)
  have src : cert.candidates=e.J:=by
    change edgeSet (s.2.filter (fun x=>c.candidate f.colors j (promisedVotes c f D id patched x) x))=_
    change edgeSet (s.2.filter (fun x=>(a.code unit).candidate f.colors j (promisedVotes (a.code unit) f D id patched x) x))=_
    simp_rw [being]
    exact (Labels.candidate_labels H J apart id).symm
  have eligible : cert.eligible=e.F Y.radius Y.degree zh rule:=by
    change univ.filter (fun v=>answer (acquisitionRadius recipe) recipe.newCutoff (clear term.censors[g.val] (fixedReference c D g.val f id patched s.2)) v
      (frozenAnswer recipe w (markSide f.colors recipe.cut) (recipe.seedBits.map (markSide f.colors))
        (clear f.censors[recipe.oldCensor.val] (fixedReference c D recipe.oldStart f id patched s.2)) v)=1)=_
    rw [rad,level,oldH,oldK,show clear term.censors[g.val] (fixedReference c D g.val f id tab s.2)=e.H zh from cl]
    rfl
  refine ⟨src,eligible,?_⟩
  apply selected_at_freeze c id patched g j recipe w f term s.2 out.2 _ policy (a.causal_candidates unit term.colors) A hash
  · intro edge
    change patched (id edge) j (indexRule D ⟨N,(run X.cfg A.training N).stamp⟩ edge)=col (id edge) (indexRule D ⟨N,(run X.cfg A.training N).stamp⟩ edge)
    simp [patched,patchField,transposeTable]
  · rw [unread]
    have fixed (x : Record n) : frozenGate c term D id patched j x=c.candidate f.colors j (vote x) x:=gate patched prior x
    simp_rw [fixed]
    rfl

end MatchingPTAS.CausalCall
