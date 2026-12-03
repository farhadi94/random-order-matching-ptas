import MatchingPTAS.SamplingTerminalMask
import MatchingPTAS.SamplingSetLabels
import MatchingPTAS.CausalFreezeMemory
import MatchingPTAS.CausalProgramExecution
import MatchingPTAS.CausalCurrentSources

/-! Identify the eligible vertices of a stored freeze certificate directly
from the final original-record bank. Only the deleted endpoint sets and the
retained physical weights enter the calculation. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset LocalPatterns PriceRound Acquisition UnknownLength
open scoped Classical
variable {O I W n cap m D : ℕ} {τ : ℚ}

set_option maxHeartbeats 1400000 in
theorem terminal_core_test (s : InnerSeries n k cap W) (hW : 0<W) (tau : ℚ) (ht : 0<tau) (steps : ℕ→ℕ)
    (i : ℕ) (p : Test W (tau:ℝ)) (base : TestRecipe k b) (colors : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (unit : Record n→ℕ)
    (side : markSide colors base.cut=s.side) (tapes : base.seedBits.map (markSide colors)=s.zs)
    (oldD : base.oldCutoff=s.d) (long : base.seedLimit=s.L) (lb : base.left=p.1.val) (rb : base.right=p.2.val)
    (start : base.oldStart=s.start) (oldCensor : cs[base.oldCensor.val]=s.X)
    (original : ∀x∈retained (bankOf s.boxes),unit x=s.w x.edge) :
    let r:=installGrid base W (s.degree i) tau (steps (s.degree i))
    let T:=clear (coveredVertices (s.sample i)) (s.K i)
    univ.filter (fun v=>answer (acquisitionRadius r) (s.degree i) T v
      (frozenAnswer r s.w s.side s.zs (clear s.X s.H) v)=1)=
      boolSet (vertexTest (s.data hW i) (tau:ℝ) p (testPrices s hW (tau:ℝ) steps i)):=by
  intro r T
  let box:=s.boxes
  let rows:=sourceRows box
  have fresh : trim T (s.degree i)=(s.data hW i).K₀:=EligibilityStability.fresh_trim_eq ..
  have old : physicalOld base cs box rows (s.data hW i).K₀=clear s.X (s.H∩(s.data hW i).K₀):=by
    change physicalOld base cs box (sourceRows box) _=_;rw [full_old_tags,start,oldCensor];rfl
  have weight (f) (hf : f∈(s.data hW i).K₀) :
      retainedWeight (fun j : Fin k=>box[j.val]) unit f=s.w f:=
    retainedWeight_consistent (bankOf s.boxes) unit s.w original ((prefix_kept s.boxes (s.offset i)) ((s.data hW i).view_sub hf))
  have pos:= (installed_grid base W (s.degree i) tau (steps (s.degree i)) hW ht).1
  ext v
  simp only [boolSet,mem_filter,mem_univ,true_and]
  let V:=view (trim T (s.degree i)) v (acquisitionRadius r)
  have sub : V⊆(s.data hW i).K₀:=fresh ▸ (show V⊆trim T (s.degree i) from filter_subset ..)
  have part : trim V r.newCutoff⊆(s.data hW i).K₀:=(filter_subset ..).trans sub
  have old' : physicalOld r cs box rows (s.data hW i).K₀=clear s.X (s.H∩(s.data hW i).K₀):=old
  have tags : physicalOld r cs box rows (trim V r.newCutoff)=clear s.X s.H∩trim V r.newCutoff:=by
    rw [physical_old_restrict r cs box rows part,old'];ext f
    simp only [clear,mem_inter,mem_filter];have h:=@part f;tauto
  have recovers:=recover_frozen r s.w (clear s.X s.H) unit colors cs box rows v V pos tags (fun f hf=>weight f (part hf))
  have side' : markSide colors r.cut=s.side:=side
  have taps : r.seedBits.map (markSide colors)=s.zs:=tapes
  rw [side',taps] at recovers
  have localEq : priceAnswer r unit colors cs box rows v V=priceAnswer r unit colors cs box rows v T:=
    priceAnswer_core_view r unit colors cs box rows T v pos
  have final:=series_callback s hW tau ht steps i p base colors cs box unit rows T v side tapes oldD long lb rb fresh (fresh.symm ▸ old) weight
  change ((frozenAnswer r s.w s.side s.zs (clear s.X s.H) v V:ℚ):ℝ)=1 ↔ _
  rw [←recovers,localEq,final];split <;> simp_all

set_option maxHeartbeats 1400000 in
theorem freeze_test (a : ProgramRecipe O I W τ) (hW : 0<W) (ht : 0<τ) (unit : Record n→ℕ)
    (o : Fin O) (i : Fin I) (p : Test W (τ:ℝ)) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket a.K D)
    (entry exit : Frame n a.K cap a.B) (before after : Finset (Record n)) (s : InnerSeries n a.K cap W) :
    let c:=a.code (cap:=cap) unit
    let j:=assigned o i.val I (priceID p)
    let g:=c.group j
    let b:=a.baseTest j
    let recipe:=a.recipes j
    let saved:=atFreeze c id tab g j recipe s.w entry exit before after
    markSide entry.colors (a.cut o)=s.side → (a.bits o).map (markSide entry.colors)=s.zs →
    a.oldDegree o=s.d → a.seedLimit o=s.L → a.newDegree o i.succ=s.degree i.val →
    b.oldStart=s.start → entry.censors[b.oldCensor.val]=s.X →
    fixedReference c D b.oldStart entry id tab before=s.H →
    fixedReference c D g.val entry id tab before=s.K i.val →
    exit.censors[g.val]=coveredVertices (s.sample i.val) →
    (∀x∈retained (bankOf s.boxes),unit x=s.w x.edge) →
    saved.eligible=boolSet (vertexTest (s.data hW i.val) (τ:ℝ) p (testPrices s hW (τ:ℝ) a.priceTime i.val)):=by
  intro c j g b recipe saved side tapes oldD L newD start oldX oldK fresh censor original
  have ij : coords j=(o,i.succ,p):=by change coords (assigned ..)=_;rw [ProgramRecipe.assigned_eq,coords_slot]
  have side' : markSide entry.colors b.cut=s.side:=by simpa [b,ProgramRecipe.baseTest,ij] using side
  have tapes' : b.seedBits.map (markSide entry.colors)=s.zs:=by simpa [b,ProgramRecipe.baseTest,ij] using tapes
  have baseD : b.oldCutoff=s.d:=by simpa [b,ProgramRecipe.baseTest,ij] using oldD
  have long : b.seedLimit=s.L:=by simpa [b,ProgramRecipe.baseTest,ij] using L
  have lb : b.left=p.1.val:=by simp [b,ProgramRecipe.baseTest,ij]
  have rb : b.right=p.2.val:=by simp [b,ProgramRecipe.baseTest,ij]
  have test:=terminal_core_test s hW τ ht a.priceTime i.val p b entry.colors entry.censors unit side' tapes' baseD long lb rb start oldX original
  have installed : recipe=installGrid b W (s.degree i.val) τ (a.priceTime (s.degree i.val)):=by
    change installGrid b W (a.newDegree (coords j).1 (coords j).2.1) _ _=_
    rw [ij,newD]
  let grid:=installGrid b W (s.degree i.val) τ (a.priceTime (s.degree i.val))
  change univ.filter (fun v=>answer (acquisitionRadius recipe) recipe.newCutoff
    (clear exit.censors[g.val] (fixedReference c D g.val entry id tab before)) v
    (frozenAnswer recipe s.w (markSide entry.colors b.cut) (b.seedBits.map (markSide entry.colors))
      (clear entry.censors[b.oldCensor.val] (fixedReference c D b.oldStart entry id tab before)) v)=1)=_
  rw [installed]
  change univ.filter (fun v=>answer (acquisitionRadius grid) (s.degree i.val)
    (clear exit.censors[g.val] (fixedReference c D g.val entry id tab before)) v
    (frozenAnswer grid s.w (markSide entry.colors b.cut) (b.seedBits.map (markSide entry.colors))
      (clear entry.censors[b.oldCensor.val] (fixedReference c D b.oldStart entry id tab before)) v)=1)=_
  rw [side',tapes',oldX,oldK,fresh,censor]
  exact test

end MatchingPTAS.CausalCall
