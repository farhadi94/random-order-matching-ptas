import MatchingPTAS.WeightRouterResidents

/-! Enumerate every retained integer record from actual buffers,
including disabled or paused copies and both frame row banks. Empty
rows incur their header cost, even when no edge identifier is emitted. -/
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources Finset
variable {n:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

structure ResidentScan (r:ResidentPlan D) where
  sections : A.core.State→List (List (Record n))
  headers : ℕ
  view : ∀s,((sections s).flatten.map Record.edge)=r.ids s
  count : ∀s,(sections s).length≤headers

def fairScan {k cap b c} (code:CopyCode n k cap b) (guard:Frame n k cap b→Bool)
    (colors:CoinPlan (Vector (Finset (Fin n)) b) c) (ss:List (Window k×Request)) (N t:ℕ) :
    ResidentScan (fairResidents code guard colors ss N t) where
  sections:=fun s=>match s.2 with
    |none=>[[]]
    |some f=>(List.finRange k).map (fun i=>f.boxes[i.val].rows)++
      (List.finRange k).map (fun i=>workRows f.scratch[i.val])
  headers:=2*k+1
  view:=by
    intro s;cases h:s.2 with
    |none=>simp [fairResidents,attachedIds,h]
    |some f=>simp [fairResidents,attachedIds,h,pool,retained,List.flatMap_def]
  count:=by
    intro s;cases h:s.2 <;> simp <;> omega

def emptyScan (W:ℕ):ResidentScan (noResidents (n:=n) W) where
  sections:=fun _=>[[]]
  headers:=1
  view:=by simp [noResidents]
  count:=by simp

def bankScan {d:ℕ} (kids:Fin d→Labeled n) (H:Fin d→ℕ) (pick:ℕ→Fin d) (cap L W:ℕ)
    (D:∀i,ChildArrayDecoder (kids i)) (r:∀i,ResidentPlan (D i)) (scan:∀i,ResidentScan (r i)) :
    ResidentScan (bankResidents kids H pick cap L W D r) where
  sections:=fun s=>s.buf::(List.finRange d).flatMap (fun i=>(scan i).sections (s.branch i))
  headers:=1+∑i,(scan i).headers
  view:=by
    intro s
    simp only [List.flatten_cons,List.map_append]
    change _++_=s.buf.map Record.edge++(List.finRange d).flatMap (fun i=>(r i).ids (s.branch i))
    apply congrArg (s.buf.map Record.edge++·)
    induction (List.finRange d) with
    | nil=>rfl
    | cons i is ih=>simp only [List.flatMap_cons,List.flatten_append,List.map_append,(scan i).view,ih]
  count:=by
    intro s
    rw [List.length_cons,List.length_flatMap]
    have all:((List.finRange d).map (fun i=>((scan i).sections (s.branch i)).length)).sum≤
        ((List.finRange d).map (fun i=>(scan i).headers)).sum:=by
      induction (List.finRange d) with
      |nil=>rfl
      |cons i is ih=>exact Nat.add_le_add ((scan i).count _) ih
    have eq:((List.finRange d).map (fun i=>(scan i).headers)).sum=∑i,(scan i).headers:=by
      rw [←List.ofFn_eq_map,List.sum_ofFn]
    rw [←eq];omega

end MatchingPTAS.WeightBlocks
