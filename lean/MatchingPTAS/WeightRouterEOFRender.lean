import MatchingPTAS.WeightRouterEOFOrder
import MatchingPTAS.WeightRouterEOFWords
import MatchingPTAS.WeightSerialRender

/-! The winner is computed from actual arrays of edges. Equal scores
retain the first offset in the decoder's fixed schedule. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial
variable {b n v : ℕ}

private theorem argmax_projection {α β : Type} (f:α→β) (score:β→ℚ) (xs:List α) :
    (xs.argmax (fun x=>score (f x))).map f = (xs.map f).argmax score := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.map_cons,List.argmax_cons,←ih]
    cases eq:xs.argmax (fun x=>score (f x)) with
    | none=>rfl
    | some y=>by_cases h:score (f x)<score (f y) <;> simp [h]

theorem greedy_distinct (ids:n≤2^v) (xs:List (Edge n)) : (greedyScan ids xs).result.Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons e xs ih=>
    let old:=greedyScan ids xs
    let ok:=checkAll (apart ids e) old.result 0
    have check:=check_all (apart ids e) old.result 0 (12*v+4) (fun f _=>(apart_spec ids e f).2.le)
    change (if ok.result then e::old.result else old.result).Nodup
    by_cases yes:ok.result=true
    · rw [if_pos yes,List.nodup_cons]
      refine ⟨?_,ih⟩
      intro inside
      have all:old.result.all (fun f=>(apart ids e f).result)=true:=check.1 ▸ yes
      have d:=List.all_eq_true.mp all e inside
      rw [(apart_spec ..).1,decide_eq_true_eq] at d
      have mem:e.lo∈WeightModel.ends e:=by simp [WeightModel.ends]
      exact Finset.disjoint_left.mp d mem mem
    · rwa [if_neg yes]

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

def candidateRows (ids:n≤2^v) := [] :: (univ : Finset (Fin b)).toList.map
  (fun i=>(greedyScan ids ((a.tags i).map Prod.fst)).result)

theorem candidate_rows (G:GraphInput n) (A:Labeled n) (matchA:AlwaysMatching A) (seen:u∈(packets G b A).support)
    (ids:n≤2^v) :
    (a.candidateRows ids).map List.toFinset=∅::choices u.keys (lookup u) ∧
      ∀rs∈a.candidateRows ids,rs.Nodup := by
  constructor
  · simp only [candidateRows,List.map_cons,List.map_map,List.toFinset_nil,choices,List.cons.injEq,true_and]
    apply List.map_congr_left
    intro i _
    exact (a.physical_greedy G A matchA seen i ids).1
  · intro rs hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact List.nodup_nil
    · obtain ⟨_,_,rfl⟩:=List.mem_map.mp h
      exact greedy_distinct ..

def finishArrays (ids:n≤2^v) :=
  selectBest (scoreReports (fun p:Key b×Record n=>p.2.edge) ids a.wordOffer a.reports) (a.candidateRows ids)

theorem physical_render (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fits:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support) (ids:n≤2^v) :
    let W:=a.outputWidth
    let U:=1+n*(W+1)
    let per:=offerGates b (indexBits (b^b)) a.exponentLimit
    let seek:=a.reports.length*(6*v+1+per+(20*W+6)*(W+W)+1+8*W)
    let scoreCost:=n*(seek+(15*W+5)*U)
    ((a.finishArrays ids).result.getD []).toFinset = render hb u ∧
      (a.finishArrays ids).gates≤(b+1)*(2*scoreCost+(20*U+6)*(U+U)) := by
  intro W U per seek scoreCost
  let offer:=fun p:Key b×Record n=>rescale b hb p.1 p.2
  let edge:=fun p:Key b×Record n=>p.2.edge
  have correct (p): (offer p).edge=edge p:=rfl
  have pw:1<2^W:=Nat.one_lt_two_pow (by dsimp [W,outputWidth];omega)
  let price:=weight (WeightDecoded.lower (offered hb u.keys (lookup u)))
  let score:=scoreReports edge ids a.wordOffer a.reports
  let qs:=a.candidateRows ids
  obtain ⟨arrays,nodup⟩:=a.candidate_rows G A matching seen ids
  have same:(a.reports.map offer).toFinset=offered hb u.keys (lookup u):=a.offers_correct hb
  have valid (rs:List (Edge n)) (mem:rs∈qs) : let h:=score rs
      h.result.value=price rs.toFinset ∧ 0<val h.result.den ∧ h.result.width≤U ∧ h.gates≤scoreCost:=by
    let es:EnumRows rs.toFinset:=⟨rs,List.perm_of_nodup_nodup_toFinset_eq (nodup rs mem) (nodup_toList _) (by simp)⟩
    have returned:rs.toFinset∈∅::choices u.keys (lookup u):=arrays ▸ List.mem_map.mpr ⟨rs,mem,rfl⟩
    have small:=candidate_card u _ returned
    have q:=score_reports edge offer correct ids pw a.wordOffer a.reports per (a.word_offer hb hn B G fits A matching seen) rs.toFinset es
    rw [same] at q
    have width:1+rs.toFinset.card*(W+1)≤U:=Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _
    exact ⟨q.1,q.2.1,q.2.2.1.le.trans width,q.2.2.2.trans
      (Nat.mul_le_mul small (Nat.add_le_add_left (Nat.mul_le_mul_left _ width) _))⟩
  have choice:=select_best score (fun rs:List (Edge n)=>price rs.toFinset) U scoreCost qs valid
  have targets:(qs.map List.toFinset).argmax price=(∅::choices u.keys (lookup u)).argmax price:=by rw [arrays]
  have proj:((a.finishArrays ids).result.map List.toFinset)=(∅::choices u.keys (lookup u)).argmax price:=
    (congrArg (Option.map List.toFinset) choice.1).trans ((argmax_projection List.toFinset price qs).trans targets)
  constructor
  · have h:=congrArg (fun p:Option (Finset (Edge n))=>p.getD ∅) proj
    cases eq:(a.finishArrays ids).result <;> simpa [render,finishOffered,WeightDecoded.heaviest,price,eq] using h
  · have len:qs.length=b+1:=by simp [qs,candidateRows]
    change (selectBest score qs).gates≤_
    exact len ▸ choice.2

end ReportArrays
end MatchingPTAS.WeightBlocks
