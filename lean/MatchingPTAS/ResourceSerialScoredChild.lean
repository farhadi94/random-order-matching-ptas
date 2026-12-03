import MatchingPTAS.ResourceSerialNumericBounds
import MatchingPTAS.ResourceSerialChildMenu
import MatchingPTAS.ResourceSerialAllocatedChild
import MatchingPTAS.ResourceSerialScoreCertificate
import MatchingPTAS.ResourceSerialPhysicalLayout

/-! A single polynomial for all clock guesses, confidence parameters and
input sizes at fixed accuracy. The additive storage allowance is for the
separately installed score and output scratch registers. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall WeightBlocks UnknownLength
variable {n b : ℕ} {τ : ℚ}

private theorem scaled_work_increase (E : Labeled n) (start : PMF (MeteredChild E.core.State)) (advance) (held W W' peak : ℕ)
    (h : RoutedChild (b:=b) E (fun _=>held) start advance held W peak) (leq : W≤W') :
      RoutedChild (b:=b) E (fun _=>held) start advance held W' peak:=by
  refine ⟨h.starts,?_,h.stored,?_⟩
  · intro r hr;have old:=h.startCost r hr;exact ⟨old.1,old.2.1.trans leq,old.2.2⟩
  · intro G ints xs len valid st hit x good
    obtain ⟨law,cost⟩:=h.receives G ints xs len valid st hit x good
    exact ⟨law,fun r hr=>let now:=cost r hr;⟨now.1,now.2.1.trans leq,now.2.2⟩⟩

private theorem scaled_same_program {O I W cap} {α : ℚ} (a : ProgramRecipe O I W α) (N retry : ℕ)
    (f g : Record n→ℕ) (q r : ℕ) (unit : f=g) (width : q=r)
    (S work peak : ℕ) (init : PMF (MeteredChild (ClockPC (Window a.K) × Option (Frame n a.K cap a.B))))
    (step : (ClockPC (Window a.K)×Option (Frame n a.K cap a.B))→Record n→
      PMF (MeteredChild (ClockPC (Window a.K)×Option (Frame n a.K cap a.B)))) :
    let reader := fun u w=>fairLabeled (a.code (cap:=cap) u) (frameGuard w)
      (packedColorTree n a.seedTime (outerRowSlots a.seedTime)) a.schedule N retry
    RoutedChild (b:=b) (reader f q) (fun _=>S) init step S work peak →
    RoutedChild (b:=b) (reader g r) (fun _=>S) init step S work peak:=by
  cases unit;cases width;exact id

set_option maxHeartbeats 4000000 in
theorem scored_fair_child (b : ℕ) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Q : ℕ,∃layout : ScoreLayout t I,∃time resident scoreBound : Polynomial ℕ,∀ n h guard N retry,0<n→Q≤guard→N≤n^2→
    ∀extra : Polynomial ℕ,
    let Λ:=logBudget n h
    let E:=t.fairLabeled I n h guard N retry inputUnits
    let S:=n*resident.eval Λ
    let peak:=S+n*extra.eval Λ+wordBits (retry+1)+1
    ∃start : PMF (MeteredChild E.core.State),∃step : E.core.State→Record n→PMF (MeteredChild E.core.State),
       RoutedChild (b:=b) E (fun _=>S) start step S (time.eval (n+Λ+retry+1)) peak ∧
       ∃setup : AllocatedChild (t.program I n scoreDen) n (t.capacity I n) b Λ N retry S peak (guard*Λ^2) start step,
         ∃engine : ScoreCertificate setup.machine (n*scoreBound.eval Λ),layout.Installed engine:=by
  obtain ⟨U,cl,sz,M,Ch,c,baseGeometry,T,Q,L,C,R,Z,Y,P,models⟩:=tuned_physical_layout t I
  let layout : ScoreLayout t I:=⟨b^b,U,cl,sz,M,Ch,c,T,C,R,Z,Y,Q,L,baseGeometry⟩
  let ratioWidth:=2*(sz+sz*(Ch+1)*M+1)+c+1
  obtain ⟨coreBound,memory⟩:=tuned_score_envelope t I U cl (b^b) Z Y ratioWidth Q L
  obtain ⟨tableBound,readBill⟩:=public_read_room T ratioWidth Y
  obtain ⟨templateBound,templates⟩:=tuned_template_room t I cl
  let scoreBound:=coreBound+tableBound+templateBound
  obtain ⟨J,F,calendar⟩:=setup_menu t I
  let a₀:=t.program I 0 scoreDen
  let shape:CopyShape:=⟨a₀.K,a₀.B,t.capacityFactor I+1,b^b,C,T,Q,L,R,Z,Y,J,F⟩
  refine ⟨Q,layout,shape.computation P,shape.storagePolynomial Polynomial.X,scoreBound,?_⟩
  intro n h guard N retry hn precision horizon extra Λ E held peak
  let a:=t.program I n scoreDen
  let cap:=t.capacity I n
  let q:=(J+3)*Λ
  let x:=n+Λ+retry+1
  let y:=shape.controlArgument x
  let X:=y+P.eval y
  let out:=Q*Λ^2+2+L*Λ
  obtain ⟨m,A,fee,model,hB,hC,hS,unit,rate,count,clock,gw,den,stages,da,low,sum,stamp,space,permitted,speed,score,menu,more⟩:=
    models n h (b^b) (guard*Λ^2) hn
  have capacity : cap≤shape.capacity*n:=t.capacity_linear I n hn
  obtain ⟨qpos,hnum,win,cmdfit,coinPos,rates,req⟩:=calendar n h
  have lift : 2^(Q*Λ^2)≤2^m.guardWidth:=gw ▸ Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ precision)
  have guardFits : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ n^2*A<2^m.guardWidth ∧ m.S<2^m.guardWidth:=
    ⟨da.trans_lt (low.trans_le lift),low.trans_le lift,sum.trans_le lift,stamp.trans_le lift⟩
  have legal:=m.recipe_commands A (fun j=>hS ▸ stages j) (hS ▸ clock)
    (fun z hz=>by rw [hS,unit];exact permitted z hz)
  have all:=shape.work_inputs P n Λ retry N cap a.schedule.length fee capacity horizon win speed
  have physical : n≤X ∧ a.K≤X ∧ cap≤X ∧ Λ≤X ∧ m.B≤X ∧ m.C≤X ∧ out≤X ∧ m.S+1≤X ∧ m.rateWidth+1≤X ∧
        m.countWidth≤X ∧ m.clockWidth≤X ∧ fee≤X:=by
    simpa only [hB,hC,hS,rate,count,clock] using all.1
  have component:=m.component_bills fee X physical
  have startFee:=computed_child_bills n a.K cap N a.B a.schedule.length q retry (F*Λ^2) X m.arrivalBill
    (m.boundaryBill fee) m.cursorBill all.2.1 component
  obtain ⟨nX,kX,cX,NX,colorsX,winX,qX,tX,wordX⟩:=all.2.1
  have finishFee:=computed_child_bills n a.K cap N a.B a.schedule.length q retry m.rateWidth X m.arrivalBill
    (m.boundaryBill fee) m.cursorBill ⟨nX,kX,cX,NX,colorsX,winX,qX,tX,by simpa only [rate] using all.2.2⟩ component
  have fixed:=fixed_work X
  have actual:=m.routed_child b A fee q N retry held peak (F*Λ^2) model qpos (horizon.trans_lt hnum) a.schedule legal
    space guardFits (unit ▸ rates) req (packed_color_width n _ a.seedTime _ coinPos)
  let raw:=fairLabeled (a.code (cap:=cap) m.units) (frameGuard m.guardWidth)
    (packedColorTree n a.seedTime (outerRowSlots a.seedTime)) a.schedule N retry
  have priced:=scaled_work_increase (b:=b) raw _ _ held _ (fixedWork X) peak actual
    (max_le (startFee.1.trans fixed.1) (finishFee.2.trans fixed.2))
  have value : (shape.computation P).eval x=fixedWork X:=shape.computation_value P x
  have occupied:=shape.admin_bound n Λ cap a.schedule.length (show 0<Λ from Nat.succ_pos _) hn capacity win
  have kept : ((q+q+1)+(q+q+1)*a.schedule.length+1)+
      adminSpace n a.K cap a.B Λ m.B out m.clockWidth m.S (m.rateWidth+1)≤held:=by
    dsimp only [held];rw [shape.storage_value]
    change ((q+q+1)+(q+q+1)*a.schedule.length+1)+adminSpace n a.K cap a.B Λ (b^b) out
      (wordBits (T*Λ+3)) (T*Λ) (R*Λ^2+1)≤n*shape.storagePolynomial Λ at occupied
    rw [hB,clock,hS,rate];exact occupied
  have revised:=scaled_work_increase (b:=b) raw _ _ held (fixedWork X) ((shape.computation P).eval x) peak priced value.symm.le
  let init:=m.startCharge q retry N held peak a.schedule
  let step:=m.childUpdate q retry held peak
  have validReader:=scaled_same_program (b:=b) (cap:=cap) a N retry m.units inputUnits m.guardWidth (guard*Λ^2)
    unit gw held ((shape.computation P).eval x) peak init step revised
  let setup : AllocatedChild a n cap b Λ N retry held peak (guard*Λ^2) init step:=
    ⟨out,q,m,unit,gw,A,fee,model,legal,horizon.trans_lt hnum,cmdfit,space,kept,rfl,rfl⟩
  let scale:=configuredScale a (literalGeometry t I n scoreDen baseGeometry) (ratioWidth*Λ)
  let execution : ScoreCertificate m (n*scoreBound.eval Λ):=
    ⟨b^b,U,cl,Z+Λ+1,Y*(Λ+1),ratioWidth*Λ,scale,score,
      ⟨sz,M,Ch,c,literalGeometry t I n scoreDen baseGeometry,rfl,rfl,more⟩,
      den,(fun j=>hS ▸ stages j),⟨A,da,guardFits.2.1,guardFits.2.2.1,guardFits.2.2.2,space⟩,menu,fun j i=>
        (Nat.add_le_add (Nat.add_le_add (memory n h hn j i) (readBill n Λ (scoreHeight a j) hn
          (stages (startSlot (priceSlots (b^b) τ) j)))) (templates n Λ hn j i)).trans_eq (by simp [scoreBound,Nat.mul_add,Λ])⟩
  have installed : layout.Installed execution:=
    ⟨hB,hC,hS,rate,rfl,rfl,rfl,rfl,rfl,rfl,rfl,more.1,more.2,HEq.rfl⟩
  exact ⟨init,step,validReader,setup,execution,installed⟩


end MatchingPTAS.Resources.Serial
