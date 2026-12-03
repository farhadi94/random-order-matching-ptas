import MatchingPTAS.ResourceSerialCallback
import MatchingPTAS.ResourceSerialMarkedSpace
import MatchingPTAS.ResourceSerialSmallSeed

namespace MatchingPTAS.Resources.Serial
open Improvement

def callbackSpaceRun {n k cap a b} (ids : n≤2^a) (W B u z : ℕ) (r : TestRecipe k b)
    (unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k)
    (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n)) (x : Fin n) (T : Finset (Edge n)) : WithGates Bool :=
  let bank : Bank n k cap:=fun j=>boxes[j.val]
  let fresh:=trimBits ids T z r.newCutoff
  let tagged:=selectOld ids B r cs boxes rows fresh.1
  let old:=trimBits ids tagged.1 z r.oldCutoff
  let seed:=seedRun ids bank unit (edgeArray old.1) r.seedLimit u z (r.seedBits.map (fun j=>χ[j.val])) ∅ 0
  let color:=χ[r.cut.val]
  let graph:=projectionBits ids color fresh.1 seed.result
  let price:=gridBits ids bank unit graph.1 r.priceLimit r.common r.step r.reg r.penalty r.iterations x (u:=u)
  let permitted:=freeCode ids color seed.result x
  let side:=readColor ids color x
  let test:=priceCompare r side.result price.result
  let out:=gAnd permitted.result test.result
  ⟨out.result,fresh.2+maxGate (acceptOld ids B r cs boxes fresh.1) rows+old.2+seed.gates+graph.2+price.gates+permitted.gates+side.gates+test.gates+out.gates⟩

def originalCallbackSpace {k b} (r : TestRecipe k b) (n cap a B D u z : ℕ) :=
  let trim:=D*(2*degreeGates a z D+1)
  trim+oldCost n k cap a B D+trim+r.seedBits.length*(D*islandCost n k cap a D r.seedLimit u z)+
    D*(2*(n*(3*a))+1+2*freeGates n a D+2)+gridBudget k cap a u D r.iterations+
    freeGates n a D+n*(3*a)+(2*(2^u*4)+4)+1

private theorem rootInside {n} (es : List (Edge n)) (weights : Edge n→ℕ) (L : ℕ)
    (colors : List (Fin n→Bool)) (M : Finset (Edge n)) (h : M⊆es.toFinset) :
    finiteOutput es weights L M colors⊆es.toFinset := by
  induction colors generalizing M with
  | nil=>exact h
  | cons c cs ih=>
    apply ih
    intro e he
    exact List.mem_toFinset.mpr ((List.mem_filter.mp (List.mem_toFinset.mp he)).1)

set_option maxHeartbeats 900000 in
theorem callback_space_run {n k cap a b} (ids : n≤2^a) (W B u z D : ℕ) (r : TestRecipe k b)
    (unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k)
    (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n)) (x : Fin n) (T : Finset (Edge n))
    (small : T.card≤D) (fits : D<2^z) (vertices : n<2^z)
    (newLimit : r.newCutoff+1<2^z) (oldLimit : r.oldCutoff+1<2^z) (seedLimit : r.seedLimit+1<2^z)
    (rowFit : rows.length≤cap) (rowBits : ∀e∈rows,recordBound B e)
    (bankBits : ∀j : Fin k,∀e∈boxes[j.val].rows,recordBound B e)
    (bounded : ∀e,retainedWeight (fun j : Fin k=>boxes[j.val]) unit e≤W)
    (weights : W≤r.priceLimit) (nomatchOverflow : D*W<2^u)
    (nogridOverflow : ∀i≤r.iterations,max r.priceLimit ((D+1)*(r.priceLimit+1)*(r.common^2)^i)<2^u) :
    let job:=callbackSpaceRun ids W B u z r unit χ cs boxes rows x T
    job.result=priceAnswer r unit χ cs boxes rows x T ∧ job.gates≤ originalCallbackSpace r n cap a B D u z := by
  let bank : Bank n k cap:=fun j=>boxes[j.val]
  let f:=trimBits ids T z r.newCutoff
  let t:=selectOld ids B r cs boxes rows f.1
  let o:=trimBits ids t.1 z r.oldCutoff
  let C:=r.seedBits.map (fun j=>χ[j.val])
  let c:=χ[r.cut.val]
  let run:=seedRun ids bank unit (edgeArray o.1) r.seedLimit u z C ∅ 0
  let gr:=projectionBits ids c f.1 run.result
  let price:=gridBits ids bank unit gr.1 r.priceLimit r.common r.step r.reg r.penalty r.iterations x (u:=u)
  let yes:=freeCode ids c run.result x
  let side:=readColor ids c x
  let test:=priceCompare r side.result price.result
  obtain ⟨ef,cf⟩:=trim_bits ids T z r.newCutoff (small.trans_lt fits) newLimit
  change f.1=_ at ef
  have sf : f.1.card≤D:=by rw [ef];exact (Finset.card_filter_le ..).trans small
  obtain ⟨et,_⟩:=select_old ids r cs boxes rows f.1 rowBits bankBits
  change t.1=_ at et
  have st : t.1.card≤D:=by rw [et];exact (Finset.card_le_card (physicalOld_subset ..)).trans sf
  obtain ⟨eo,co⟩:=trim_bits ids t.1 z r.oldCutoff (st.trans_lt fits) oldLimit
  change o.1=_ at eo
  have so : o.1.card≤D:=by rw [eo];exact (Finset.card_filter_le ..).trans st
  obtain ⟨es,ss⟩:=island_run ids bank unit (edgeArray o.1) r.seedLimit u z W D C ∅ 0
    (by simpa using so) (by simp) vertices seedLimit bounded nomatchOverflow
  change run.result=_ at es
  have fine : run.result.card≤D:=by
    rw [es];apply (Finset.card_le_card (rootInside _ _ _ _ _ (Finset.empty_subset _))).trans
    apply (List.toFinset_card_le _).trans;simpa using so
  obtain ⟨eg,cg⟩:=projection_bits ids c f.1 run.result
  change gr.1=_ at eg
  have sg : gr.1.card≤D:=by rw [eg];exact (Finset.card_filter_le ..).trans sf
  obtain ⟨ep,cp⟩:=grid_bits (u:=u) ids bank unit gr.1 r.priceLimit r.common r.step r.reg r.penalty D r.iterations sg
    (fun e _=>(bounded e).trans weights) nogridOverflow x
  change (val price.result:ℤ)=_ at ep
  obtain ⟨ey,cy⟩:=free_code ids c run.result x
  obtain ⟨em,cm⟩:=read_color ids c x
  obtain ⟨ex,cx⟩:=price_compare r side.result price.result
  change yes.result=_ at ey;change side.result=_ at em;change test.result=_ at ex
  constructor
  · change (yes.result && test.result)=priceAnswer r unit χ cs boxes rows x T
    rw [ey,ex,em]
    have cast : (val price.result:ℚ)=(gridIter gr.1 (retainedWeight bank unit) r.priceLimit r.common r.step r.reg r.penalty r.iterations x:ℚ):=by exact_mod_cast ep
    simp only [pricePass,cast,eg,es,eo,et,ef,priceAnswer,bank,C,List.map_map,markSide,c,Function.comp_def]
    rfl
  · let tr:=D*(2*degreeGates a z D+1)
    have trimCost (x : ℕ) (h:x≤D) : x*(2*degreeGates a z x+1)≤tr:=by unfold tr degreeGates;gcongr
    have f0 : f.2≤tr:=cf.trans (trimCost _ small)
    have o0 : o.2≤tr:=co.trans (trimCost _ st)
    have t0 : maxGate (acceptOld ids B r cs boxes f.1) rows≤oldCost n k cap a B D:=by
      apply max_gate;intro y hy
      apply (accept_old ids r cs boxes f.1 y (rowBits y hy) bankBits).2.trans
      unfold oldCost;gcongr
    have ss0 : run.gates≤r.seedBits.length*(D*islandCost n k cap a D r.seedLimit u z):=by
      apply ss.trans;simp only [C,List.length_map,Nat.zero_add,length_edgeArray];gcongr
    have gg : gr.2≤D*(2*(n*(3*a))+1+2*freeGates n a D+2):=cg.trans (by unfold freeGates;gcongr)
    have yy : yes.gates≤freeGates n a D:=cy.trans (by unfold freeGates;gcongr)
    change price.gates≤_ at cp;change side.gates≤_ at cm;change test.gates≤_ at cx
    change f.2+maxGate (acceptOld ids B r cs boxes f.1) rows+o.2+run.gates+gr.2+price.gates+yes.gates+side.gates+test.gates+1≤_
    unfold originalCallbackSpace;change _≤tr+_+tr+_+_+_+_+_+_+1;omega

theorem callback_space_result {n k cap a b} (ids:n≤2^a) (W B u z : ℕ) (r : TestRecipe k b)
    (unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k)
    (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n)) (x : Fin n) (T : Finset (Edge n)) :
    (callbackSpaceRun ids W B u z r unit χ cs boxes rows x T).result=(answerCircuit ids W B u z r unit χ cs boxes rows x T).result:=rfl

end MatchingPTAS.Resources.Serial
