import MatchingPTAS.ResourceSerialIslands
import MatchingPTAS.ResourceSerialROM

namespace MatchingPTAS.Resources.Serial
open Improvement

def seedEdge {n k cap a} (ids : n≤2^a) (bank : Bank n k cap) (unit : Record n→ℕ)
    (es : List (Edge n)) (M : Finset (Edge n)) (color : Finset (Fin n)) (L u w : ℕ) (e : Edge n) :=
  let balloon:=coloredBall ids color es e.lo L
  let vertices:=balloon.result.rows.toFinset
  let ok:=legalBall ids color M balloon.result w L
  let inside:=insideRows ids es.toFinset vertices
  let solve:=localSolve ids bank unit u inside.result
  let old:=checkEdge ids e (edgeArray M)
  let new:=checkEdge ids e (edgeArray solve.result)
  let out:=muxBit ok.result new.result old.result
  WithGates.mk out.result (balloon.gates+ok.gates+inside.gates+solve.gates+old.gates+new.gates+out.gates)

def seedEdgeCost (n k cap a D L u w : ℕ) :=
  (D*(2*(n*(3*a))+1)+L*(D*(4*(n*(3*a))+1)))+
  (n*(5*w)+(6*w+1)+n*(n*(3*a))+D*(2*(n*(3*a))+2)+2)+D*(2*(n*(3*a))+1)+
  2^D*maskGates k cap u a D+D*(6*a)+D*(6*a)+4

theorem seed_edge {n k cap a} (ids : n≤2^a) (bank : Bank n k cap) (unit : Record n→ℕ)
    (es : List (Edge n)) (M : Finset (Edge n)) (color : Finset (Fin n)) (L u w W D : ℕ) (e : Edge n)
    (esSize : es.length≤D) (mSize : M.card≤D) (vertices : n<2^w) (limit : L+1<2^w)
    (bounded : ∀e,retainedWeight bank unit e≤W) (precision : D*W<2^u) :
    (seedEdge ids bank unit es M color L u w e).result=
        finiteAnswer es M (retainedWeight bank unit) (fun v=>decide (v∈color)) L e ∧
    (seedEdge ids bank unit es M color L u w e).gates≤seedEdgeCost n k cap a D L u w := by
  let ball:=coloredBall ids color es e.lo L
  let s:=ball.result.rows.toFinset
  let ok:=legalBall ids color M ball.result w L
  let side:=fun v=>decide (v∈color)
  let A:=insideRows ids es.toFinset s
  let solve:=localSolve ids bank unit u A.result
  obtain ⟨be,bc⟩:=colored_ball ids color es e.lo L
  change s=layers (activeEdges es side) e.lo L at be
  obtain ⟨legal,lc⟩:=legal_ball ids color M ball.result w L vertices limit
  change ok.result=decide (_ ∧ _ ∧ _) at legal
  obtain ⟨ae,ac⟩:=inside_rows ids es.toFinset s
  change A.result=_ at ae
  have esCard : es.toFinset.card≤D:=(List.toFinset_card_le _).trans esSize
  have aSize : A.result.card≤D:=by rw [ae];exact (Finset.card_filter_le ..).trans esCard
  obtain ⟨se,sc⟩:=local_search ids bank unit u W A.result bounded ((Nat.mul_le_mul_right _ aSize).trans_lt precision)
  change solve.result=_ at se;change solve.gates≤_ at sc
  have sSize : solve.result.card≤D:=by rw [se,fastOpt_eq];exact (Finset.card_le_card (localOpt_spec _ _).1.1).trans aSize
  obtain ⟨old,oc⟩:=check_edge ids e (edgeArray M)
  obtain ⟨new,nc⟩:=check_edge ids e (edgeArray solve.result)
  simp only [mem_edgeArray] at old new
  constructor
  · let condition:=s.card≤L ∧ s.filter (fun v=>decide (v∈color)=true)=s ∧ closedArray M s
    change ok.result=decide condition at legal
    have sem : finiteAnswer es M (retainedWeight bank unit) side L e=
        (if condition then decide (e∈solve.result) else decide (e∈M)):=by
      unfold finiteAnswer
      simp only [←be,se,ae,condition,side]
    rw [show finiteAnswer es M (retainedWeight bank unit) (fun v=>decide (v∈color)) L e=_ from sem]
    change (muxBit ok.result (checkEdge ids e (edgeArray solve.result)).result
        (checkEdge ids e (edgeArray M)).result).result=_
    by_cases h:condition <;> simp [muxBit,gAnd,gOr,gNot,new,old,legal,h]
  · have bg : ball.gates≤D*(2*(n*(3*a))+1)+L*(D*(4*(n*(3*a))+1)):=bc.trans (by gcongr)
    have lg : ok.gates≤n*(5*w)+(6*w+1)+n*(n*(3*a))+D*(2*(n*(3*a))+2)+2:=lc.trans (by gcongr)
    have ag : A.gates≤D*(2*(n*(3*a))+1):=ac.trans (by gcongr)
    have mg : maskGates k cap u a A.result.card≤maskGates k cap u a D:=by unfold maskGates;gcongr
    have sg : solve.gates≤2^D*maskGates k cap u a D:=sc.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) aSize) mg)
    rw [length_edgeArray] at oc nc
    have ow:=oc.trans (Nat.mul_le_mul_right _ mSize)
    have nw:=nc.trans (Nat.mul_le_mul_right _ sSize)
    change ball.gates+ok.gates+A.gates+solve.gates+(checkEdge ids e (edgeArray M)).gates+
       (checkEdge ids e (edgeArray solve.result)).gates+4≤_
    unfold seedEdgeCost;omega

def seedRun {n k cap a} (ids : n≤2^a) (bank : Bank n k cap) (unit : Record n→ℕ) (es : List (Edge n))
    (L u w : ℕ) : List (Finset (Fin n))→Finset (Edge n)→ℕ→WithGates (Finset (Edge n))
  | [],M,spent=>⟨M,spent⟩
  | color::cs,M,spent=>let pass:=markedRows (seedEdge ids bank unit es M color L u w) es [] 0
                       seedRun ids bank unit es L u w cs pass.result.toFinset (spent+pass.gates)

theorem seed_run {n k cap a} (ids : n≤2^a) (bank : Bank n k cap) (unit : Record n→ℕ) (es : List (Edge n))
    (L u w W D : ℕ) (colors : List (Finset (Fin n))) (M : Finset (Edge n)) (spent : ℕ)
    (esSize : es.length≤D) (mSize : M.card≤D) (vertices : n<2^w) (limit : L+1<2^w)
    (bounded : ∀e,retainedWeight bank unit e≤W) (precision : D*W<2^u) :
    let job:=seedRun ids bank unit es L u w colors M spent
    job.result=finiteOutput es (retainedWeight bank unit) L M (colors.map (fun c v=>decide (v∈c))) ∧
    job.gates≤spent+colors.length*(es.length*seedEdgeCost n k cap a D L u w) := by
  induction colors generalizing M spent with
  | nil=>simp [seedRun,finiteOutput]
  | cons c cs ih=>
    let choose:=seedEdge ids bank unit es M c L u w
    let pass:=markedRows choose es [] 0
    have one (e : Edge n):=seed_edge ids bank unit es M c L u w W D e esSize mSize vertices limit bounded precision
    obtain ⟨eq,cost⟩:=marked_rows choose es [] 0 _ (fun e _=>(one e).2)
    have sem : pass.result=es.filter (finiteAnswer es M (retainedWeight bank unit) (fun v=>decide (v∈c)) L):=by
      have ex : (fun e=>(choose e).result)=finiteAnswer es M (retainedWeight bank unit) (fun v=>decide (v∈c)) L:=funext (fun e=>(one e).1)
      simpa only [pass,List.reverse_nil,List.nil_append,ex] using eq
    have m : pass.result.toFinset.card≤D:=(List.toFinset_card_le _).trans (by rw [sem];exact (List.length_filter_le ..).trans esSize)
    obtain ⟨out,work⟩:=ih pass.result.toFinset (spent+pass.gates) m
    constructor
    · change (seedRun ids bank unit es L u w cs pass.result.toFinset (spent+pass.gates)).result=_
      rw [out,sem];rfl
    · apply work.trans
      have cheap : pass.gates≤es.length*seedEdgeCost n k cap a D L u w:=by simpa [pass] using cost
      rw [List.length_cons,Nat.succ_mul];omega

end MatchingPTAS.Resources.Serial
