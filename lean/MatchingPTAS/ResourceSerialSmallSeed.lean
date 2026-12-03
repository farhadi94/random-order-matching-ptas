import MatchingPTAS.ResourceSerialSeed
import MatchingPTAS.ImprovementQuantitative

namespace MatchingPTAS.Resources.Serial
open Improvement

theorem island_size {n} (es : List (Edge n)) (x : Fin n) (r : ℕ) :
    (layers es x r).card≤2*es.length+1 := by
  have contained (j : ℕ) : layers es x j⊆insert x (incidentSet es.toFinset):=by
    induction j with
    | zero=>simp [layers]
    | succ j ih=>
      intro v hv;rw [layers,layer,layer_from] at hv
      rcases hv with prior|⟨e,he,_,p⟩
      · exact ih prior
      · apply Finset.mem_insert_of_mem
        rcases p with h|h
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,List.mem_toFinset.mpr he,h.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,List.mem_toFinset.mpr he,h.symm⟩)
  apply (Finset.card_le_card (contained r)).trans
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right ((incidentSet_card _).trans (Nat.mul_le_mul_left 2 (List.toFinset_card_le _))) 1)

theorem colored_rows {n a} (ids : n≤2^a) (color : Finset (Fin n)) (es : List (Edge n)) (x : Fin n) (L : ℕ) :
    (coloredBall ids color es x L).result.rows.length≤2*es.length+1:=by
  let job:=coloredBall ids color es x L
  let kept:=activeEdges es (fun z=>decide (z∈color))
  change job.result.rows.length≤_
  rw [←List.toFinset_card_of_nodup job.result.simple,show job.result.rows.toFinset=_ from (colored_ball ids color es x L).1]
  exact (island_size kept x L).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (List.length_filter_le ..)) 1)

theorem legal_small {n a} (ids : n≤2^a) (color : Finset (Fin n)) (M : Finset (Edge n)) (above : Vertices n)
    (w L D : ℕ) (size : n<2^w) (limit : L+1<2^w) (num:above.rows.length≤2*D+1):
    (legalBall ids color M above w L).gates≤
       (2*D+1)*(5*w)+(6*w+1)+(2*D+1)*(n*(3*a))+M.card*(2*(n*(3*a))+2)+2 := by
  obtain ⟨_,gs⟩:=list_at_most w L above.rows (above.length_le.trans_lt size) limit
  obtain ⟨_,gp⟩:=check_all (readVertex ids (vertexRows color)) above.rows 0 _ (fun v _=>(read_vertex ids (vertexRows color) v).2)
  obtain ⟨_,gc⟩:=closure_spec ids M above.rows.toFinset
  simp only [legalBall,gs,Nat.zero_add,gAnd]
  simp only [Nat.zero_add] at gp
  have lowCount:=Nat.mul_le_mul_right (5*w) num
  have b:=gp.trans (Nat.mul_le_mul_right (n*(3*a)) num)
  omega

def islandCost (n k cap a D L u w : ℕ) :=
  (D*(2*(n*(3*a))+1)+L*(D*(4*(n*(3*a))+1)))+
  ((2*D+1)*(5*w)+(6*w+1)+(2*D+1)*(n*(3*a))+D*(2*(n*(3*a))+2)+2)+D*(2*(n*(3*a))+1)+
  2^D*maskGates k cap u a D+D*(6*a)+D*(6*a)+4

theorem island_gates {n k cap a} (ids : n≤2^a) (bank : Bank n k cap) (unit : Record n→ℕ)
    (es : List (Edge n)) (M : Finset (Edge n)) (color : Finset (Fin n)) (L u w W D : ℕ) (e : Edge n)
    (esSize : es.length≤D) (mSize : M.card≤D) (vertices : n<2^w) (limit : L+1<2^w)
    (bounded : ∀e,retainedWeight bank unit e≤W) (precision : D*W<2^u) :
    (seedEdge ids bank unit es M color L u w e).result=
        finiteAnswer es M (retainedWeight bank unit) (fun v=>decide (v∈color)) L e ∧
    (seedEdge ids bank unit es M color L u w e).gates≤ islandCost n k cap a D L u w := by
  let ball:=coloredBall ids color es e.lo L
  let s:=ball.result.rows.toFinset
  let ok:=legalBall ids color M ball.result w L
  let side:=fun v=>decide (v∈color)
  let A:=insideRows ids es.toFinset s
  let solve:=localSolve ids bank unit u A.result
  obtain ⟨be,bc⟩:=colored_ball ids color es e.lo L
  change s=layers (activeEdges es side) e.lo L at be
  obtain ⟨legal,_⟩:=legal_ball ids color M ball.result w L vertices limit
  have lc:=legal_small ids color M ball.result w L D vertices limit ((colored_rows ids color es e.lo L).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 esSize) 1))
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
    have lg : ok.gates≤(2*D+1)*(5*w)+(6*w+1)+(2*D+1)*(n*(3*a))+D*(2*(n*(3*a))+2)+2:=lc.trans (by gcongr)
    have ag : A.gates≤D*(2*(n*(3*a))+1):=ac.trans (by gcongr)
    have mg : maskGates k cap u a A.result.card≤maskGates k cap u a D:=by unfold maskGates;gcongr
    have sg : solve.gates≤2^D*maskGates k cap u a D:=sc.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) aSize) mg)
    rw [length_edgeArray] at oc nc
    have ow:=oc.trans (Nat.mul_le_mul_right _ mSize)
    have nw:=nc.trans (Nat.mul_le_mul_right _ sSize)
    change ball.gates+ok.gates+A.gates+solve.gates+(checkEdge ids e (edgeArray M)).gates+
       (checkEdge ids e (edgeArray solve.result)).gates+4≤_
    unfold islandCost;omega

theorem island_run {n k cap a} (ids : n≤2^a) (bank : Bank n k cap) (unit : Record n→ℕ) (es : List (Edge n))
    (L u w W D : ℕ) (colors : List (Finset (Fin n))) (M : Finset (Edge n)) (spent : ℕ)
    (esSize : es.length≤D) (mSize : M.card≤D) (vertices : n<2^w) (limit : L+1<2^w)
    (bounded : ∀e,retainedWeight bank unit e≤W) (precision : D*W<2^u) :
    let job:=seedRun ids bank unit es L u w colors M spent
    job.result=finiteOutput es (retainedWeight bank unit) L M (colors.map (fun c v=>decide (v∈c))) ∧
    job.gates≤spent+colors.length*(es.length*islandCost n k cap a D L u w) := by
  induction colors generalizing M spent with
  | nil=>simp [seedRun,finiteOutput]
  | cons c cs ih=>
    let choose:=seedEdge ids bank unit es M c L u w
    let pass:=markedRows choose es [] 0
    have one (e : Edge n):=island_gates ids bank unit es M c L u w W D e esSize mSize vertices limit bounded precision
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
      have cheap : pass.gates≤es.length*islandCost n k cap a D L u w:=by simpa [pass] using cost
      rw [List.length_cons,Nat.succ_mul];omega

end MatchingPTAS.Resources.Serial
