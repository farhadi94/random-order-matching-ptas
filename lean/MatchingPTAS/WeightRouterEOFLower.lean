import MatchingPTAS.WeightSerialLower
import MatchingPTAS.WeightSerialCandidateScore

/-! A scan takes the endpoints and the weight words from the physical occurrence.
Two copies of a semantic label may represent the same rational by different
unreduced numerator and denominator pairs. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources.Serial
variable {n w v : ℕ}

def reportLower {R : Type} (edge:R→Edge n) (ids : n≤2^v) (e : Edge n) (bits : R→WithGates (Word w×Word w)) :
    List R→WithGates (Word w×Word w)
  | []=>⟨(zero w,fromNat w 1),0⟩
  | r::xs=>
    let old:=reportLower edge ids e bits xs
    let eq:=edgeSame ids (edge r) e
    let q:=bits r
    let cmp:=atMost (wordRatio old.result) (wordRatio q.result)
    let use:=gAnd eq.result cmp.result
    let a:=muxWord use.result q.result.1 old.result.1
    let d:=muxWord use.result q.result.2 old.result.2
    ⟨(a.result,d.result),old.gates+eq.gates+q.gates+cmp.gates+use.gates+a.gates+d.gates⟩

private theorem record_lower_cons (r : Record n) (xs : List (Record n)) (e : Edge n) :
    WeightDecoded.lower (r::xs).toFinset e=
      if r.edge=e then max r.weight (WeightDecoded.lower xs.toFinset e) else WeightDecoded.lower xs.toFinset e:=by
  classical
  by_cases h:r.edge=e
  · simp [WeightDecoded.lower,h,filter_insert,fold_insert_idem]
  · simp [WeightDecoded.lower,h,filter_insert]

theorem report_lower {R : Type} (edge:R→Edge n) (label:R→Record n) (edge_agrees:∀r,(label r).edge=edge r) (ids : n≤2^v) (pw : 1<2^w) (e : Edge n) (bits : R→WithGates (Word w×Word w))
    (xs : List R) (work : ℕ)
    (valid : ∀r∈xs,let z:=bits r
      labelValue z.result=(label r).weight ∧ 0<val z.result.2 ∧ z.gates≤work) :
    let z:=reportLower edge ids e bits xs
    labelValue z.result=WeightDecoded.lower (xs.map label).toFinset e ∧ 0<val z.result.2 ∧
      z.gates≤xs.length*(6*v+1+work+(20*w+6)*(w+w)+1+8*w) := by
  intro z
  induction xs with
  | nil=>simp [z,reportLower,labelValue,WeightDecoded.lower,fromNat_val _ _ pw]
  | cons r xs ih=>
    let old:=reportLower edge ids e bits xs
    let q:=bits r
    obtain ⟨vold,pold,cold⟩:=ih (fun x hx=>valid x (List.mem_cons_of_mem _ hx))
    obtain ⟨vnew,pnew,cnew⟩:=valid r (List.mem_cons_self ..)
    obtain ⟨eq,ec⟩:=edge_same ids (edge r) e
    obtain ⟨cmp,cc⟩:=compare_fraction (wordRatio old.result) (wordRatio q.result) pold pnew
    change (atMost _ _).result=decide (labelValue old.result≤labelValue q.result) at cmp
    change (atMost _ _).gates≤(20*w+6)*(w+w) at cc
    let use:=gAnd (edgeSame ids (edge r) e).result (atMost (wordRatio old.result) (wordRatio q.result)).result
    have choose : use.result=true ↔ (edge r)=e ∧ WeightDecoded.lower (xs.map label).toFinset e≤(label r).weight:=by
      simp only [use,gAnd,eq,cmp,Bool.and_eq_true,decide_eq_true_eq]
      rw [show labelValue old.result=_ from vold,show labelValue q.result=_ from vnew]
    have out : z.result=if use.result then q.result else old.result:=by
      change ((muxWord use.result _ _).result,(muxWord use.result _ _).result)=_
      simp only [(muxWord_exact ..).1]
      cases use.result <;> rfl
    refine ⟨?_,?_,?_⟩
    · rw [out,List.map_cons,record_lower_cons,edge_agrees]
      by_cases h:(edge r)=e
      · rw [if_pos h]
        by_cases keep:WeightDecoded.lower (xs.map label).toFinset e≤(label r).weight
        · rw [if_pos (choose.mpr ⟨h,keep⟩),max_eq_left keep];exact vnew
        · rw [if_neg (fun x=>keep (choose.mp x).2),max_eq_right (le_of_not_ge keep)];exact vold
      · rw [if_neg h,if_neg (fun x=>h (choose.mp x).1)];exact vold
    · rw [out];split <;> assumption
    · change old.gates+(edgeSame ids (edge r) e).gates+q.gates+(atMost _ _).gates+use.gates+
        (muxWord use.result _ _).gates+(muxWord use.result _ _).gates≤_
      rw [ec,(muxWord_exact ..).2,(muxWord_exact ..).2,List.length_cons,Nat.succ_mul xs.length]
      change old.gates+(6*v+1)+q.gates+(atMost (wordRatio old.result) (wordRatio q.result)).gates+1+4*w+4*w≤_
      change old.gates≤_ at cold
      change q.gates≤_ at cnew
      omega

def scoreReports {R : Type} (edge:R→Edge n) (ids : n≤2^v) (bits : R→WithGates (Word w×Word w)) (offers : List R)
    (edges : List (Edge n)) : WithGates Fraction :=
  let labels:=edges.map (fun e=>reportLower edge ids e bits offers)
  let total:=sumWeights (labels.map WithGates.result) zeroRatio 0
  ⟨total.result,(labels.map WithGates.gates).sum+total.gates⟩

theorem score_reports {R : Type} (edge:R→Edge n) (label:R→Record n) (edge_agrees:∀r,(label r).edge=edge r) (ids : n≤2^v) (pw : 1<2^w) (bits : R→WithGates (Word w×Word w))
    (offers : List R) (cost : ℕ)
    (valid : ∀r∈offers,let z:=bits r
      labelValue z.result=(label r).weight ∧ 0<val z.result.2 ∧ z.gates≤cost)
    (E : Finset (Edge n)) (es : EnumRows E) :
    let h:=E.card
    let seek:=offers.length*(6*v+1+cost+(20*w+6)*(w+w)+1+8*w)
    let width:=1+h*(w+1)
    let run:=scoreReports edge ids bits offers es.rows
    run.result.value=weight (WeightDecoded.lower (offers.map label).toFinset) E ∧ 0<val run.result.den ∧
      run.result.width=width ∧ run.gates≤h*(seek+(15*w+5)*width) := by
  intro h seek width run
  let get:=fun e=>reportLower edge ids e bits offers
  let labels:=es.rows.map get
  let nums:=labels.map WithGates.result
  let total:=sumWeights nums zeroRatio 0
  have price (e):=(report_lower edge label edge_agrees ids pw e bits offers cost valid)
  have pos (p) (hp:p∈nums) : 0<val p.2:=by
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
    obtain ⟨e,_,rfl⟩:=List.mem_map.mp hz
    exact (price e).2.1
  obtain ⟨sum,reg,work⟩:=sum_weights nums zeroRatio 0 (by decide) pos
  have len : nums.length=h:=by simp [nums,labels,h,es.len]
  have digits : total.result.width=width:=by
    change (sumWeights nums zeroRatio 0).result.width=1+h*(w+1)
    rw [reg,len];rfl
  have weights : (nums.map labelValue).sum=weight (WeightDecoded.lower (offers.map label).toFinset) E:=by
    have eq : nums.map labelValue=es.rows.map (WeightDecoded.lower (offers.map label).toFinset):=by
      simp only [nums,labels,List.map_map]
      apply List.map_congr_left
      intro e _
      exact (price e).1
    rw [eq];exact ((es.perm.map _).sum_eq).trans (Finset.sum_map_toList ..)
  have tally : (labels.map WithGates.gates).sum≤h*seek:=by
    apply (List.sum_le_card_nsmul _ _ (by
      intro z hz
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hz
      obtain ⟨e,_,rfl⟩:=List.mem_map.mp hq
      exact (price e).2.2)).trans_eq
    simp [labels,es.len,h,seek]
  change total.result.value=zeroRatio.value+(nums.map labelValue).sum at sum
  rw [weights] at sum
  have zeroValue : zeroRatio.value=0:=by simp [zeroRatio,Fraction.value]
  rw [zeroValue,zero_add] at sum
  refine ⟨sum,
    sum_den_positive nums _ 0 (by decide) pos,digits,?_⟩
  change (labels.map WithGates.gates).sum+total.gates≤_
  have wcost : total.gates≤h*((15*w+5)*width):=by
    change total.gates≤0+nums.length*((15*w+5)*(zeroRatio.width+nums.length*(w+1))) at work
    rwa [Nat.zero_add,len] at work
  exact (Nat.add_le_add tally wcost).trans_eq (Nat.mul_add ..).symm

end MatchingPTAS.WeightBlocks
