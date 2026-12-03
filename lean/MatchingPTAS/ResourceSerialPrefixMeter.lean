import MatchingPTAS.ResourceSerialPayErasure
import MatchingPTAS.ResourceFairPaidPath
import MatchingPTAS.ResourceFairReachGrid

/-! # A horizon guess may be retired before its requested quotas finish
Only boundaries actually crossed up to this prefix are visited. The initial
plan uses N labels even when the received prefix has a different length. -/
namespace MatchingPTAS.Resources.Serial
variable {n k cap b c retry : ℕ}

theorem prefix_valid_labels (P : Record n→Prop) (p : List (Window k×ℕ)) (xs : List (Record n))
    (ok : ∀x∈xs,P x) : ∀o∈prefixOps p xs,validOp P o:=by
  have entries (js : List (Window k)) : ∀o∈entryOps (X:=Record n) js,validOp P o:=by
    intro o h;obtain ⟨j,_,rfl⟩:=List.mem_map.mp h;intro _ _ h;cases h
  have run (pc : ClockPC (Window k)) : ∀o∈oneTrace pc xs,validOp P o:=by
    induction xs generalizing pc with
    | nil=>simp [oneTrace]
    | cons x xs ih=>
      intro o ho;simp only [oneTrace,List.mem_append,List.mem_cons] at ho
      rcases ho with (rfl|h)|h
      · intro _ a eq;cases eq;exact ok _ List.mem_cons_self
      · exact entries _ _ h
      · exact ih (fun a h=>ok _ (List.mem_cons_of_mem _ h)) _ _ h
  intro o ho;obtain h|h:=List.mem_append.mp ho
  · exact entries _ _ h
  · exact run _ _ h

theorem priced_prefix (plan : List (Window k×ℕ)) (xs : List (Record n)) (a b : ℕ) :
    ((prefixOps plan xs).map (Op.cost a b)).sum≤xs.length*a+plan.length*b:=by
  let ops:=prefixOps plan xs
  have count (ls : List (Operation n k)) :
      (ls.map (Op.cost a b)).sum=(ls.map clockCost).sum*a+(ls.length-(ls.map clockCost).sum)*b ∧ (ls.map clockCost).sum≤ls.length:=by
    induction ls with
    | nil=>simp
    | cons o ls ih=>
      have h:=ih.2
      cases o with
      | arrival z r=>
        have sub:ls.length+1-(1+(ls.map clockCost).sum)=ls.length-(ls.map clockCost).sum:=by omega
        simp only [List.map_cons,List.sum_cons,List.length_cons,clockCost,Op.cost,ih.1,sub,Nat.add_mul,one_mul]
        constructor <;> omega
      | boundary w=>
        have minus:ls.length+1-(ls.map clockCost).sum=(ls.length-(ls.map clockCost).sum)+1:=by omega
        simp only [List.map_cons,List.sum_cons,List.length_cons,clockCost,Op.cost,ih.1,Nat.zero_add,minus,Nat.succ_mul]
        constructor <;> omega
  have c:=(count ops).1
  have x: (ops.map clockCost).sum=xs.length:=prefix_arrival_count ..
  rw [c,x]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right b (by have:=prefixOps_length plan xs;dsimp [ops];omega)) _

theorem paid_ops_reached (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (bits : WordTape retry)
    (R : ℕ→Option (Frame n k cap b)→Prop) (pay : Option (Frame n k cap b)→Operation n k→ℕ)
    (a bnd : ℕ) (ops : List (Operation n k)) (state : Option (Frame n k cap b)) (v i spent : ℕ)
    (start : R v state)
    (cost : ∀o∈ops,∀v f,R v f→pay f o≤o.cost a bnd)
    (next : ∀o∈ops,∀v f j,R v f→R (v+clockCost o) (fairPath (frameAction code guard o f) bits j)) :
    let meter:=paidOps code guard (repaired bits) pay ops state i spent
    meter.2≤spent+(ops.map (Op.cost a bnd)).sum ∧ ∃f,meter.1.out=some f ∧ R (v+(ops.map clockCost).sum) f := by
  induction ops generalizing state v i spent with
  | nil=>simp [paidOps,start]
  | cons o os ih=>
    let tree:=frameAction code guard o state
    let f:=fairPath tree bits i
    have eq:=repair_path tree bits i
    have source:=next o List.mem_cons_self v state i start
    obtain ⟨work,fin,reach,ok⟩:=ih f (v+clockCost o) (fairNext tree bits i) (spent+pay state o) source
      (fun z h=>cost z (List.mem_cons_of_mem _ h)) (fun z h=>next z (List.mem_cons_of_mem _ h))
    have fee:=cost o List.mem_cons_self v state start
    simp only [paidOps,show trail (frameAction code guard o state) (repaired bits) i=_ from eq,List.map_cons,List.sum_cons]
    exact ⟨work.trans (by omega),fin,reach,by simpa only [Nat.add_assoc] using ok⟩

/-- Run the same unknown-length copy on a truncated physical stream. The
public order here is quotas, colors, then the actual initial and subsequent
boundaries. The cursor is preserved for every fair tape. -/
def meteredPrefix (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (N : ℕ) (xs : List (Record n)) (bits : WordTape retry) (pay : Option (Frame n k cap b)→Operation n k→ℕ) :=
  let quota:=planTree N ss N le_rfl
  let plan:=fairPath quota bits 0
  let next:=fairNext quota bits 0
  let start:=emptyFrame (k:=k) (cap:=cap) (fairPath colors bits next)
  paidOps code guard (repaired bits) pay (prefixOps plan xs) (if guard start then some start else none) (fairNext colors bits next) 0

theorem prefix_meter (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (N : ℕ) (xs : List (Record n)) (bits : WordTape retry) (pay : Option (Frame n k cap b)→Operation n k→ℕ)
    (P : Record n→Prop) (input:∀x∈xs,P x) (ok:Window k→Prop) (legal:∀z∈ss,ok z.1)
    (R : ℕ→Option (Frame n k cap b)→Prop) (a bnd : ℕ)
    (initial:∀z,let f:=emptyFrame (k:=k) (cap:=cap) z;R 0 (if guard f then some f else none))
    (cost : ∀o,validOp P o→(match o with | .boundary w=>ok w | .arrival ..=>True)→∀v f,R v f→pay f o≤o.cost a bnd)
    (step : ∀o,validOp P o→(match o with | .boundary w=>ok w | .arrival ..=>True)→∀v f j,R v f→
      R (v+clockCost o) (fairPath (frameAction code guard o f) bits j)) :
    let run:=meteredPrefix code guard colors ss N xs bits pay
    run.2≤xs.length*a+ss.length*bnd ∧ ∃f,run.1.out=some f ∧ R xs.length f:=by
  intro run
  let quota:=planTree N ss N le_rfl
  let plan:=fairPath quota bits 0
  have path:=repair_path quota bits 0
  have law:=trail_supported quota (repaired bits) 0 plan (congrArg Trail.out path)
  rw [planTree_law] at law
  have labels:plan.map Prod.fst=ss.map Prod.fst:=(drawnPlan_spec ss N plan law).1
  have length:plan.length=ss.length:=by simpa using congrArg List.length labels
  have valid: ∀v∈plan,ok v.1:=by
    intro v h
    have key:v.1∈ss.map Prod.fst:=labels ▸ List.mem_map.mpr ⟨v,h,rfl⟩
    obtain ⟨z,hz,e⟩:=List.mem_map.mp key;exact e ▸ legal z hz
  let z:=fairPath colors bits (fairNext quota bits 0)
  let init:=emptyFrame (k:=k) (cap:=cap) z
  let f:=if guard init then some init else none
  have ops:=prefix_valid_labels P plan xs input
  have legalStep:=prefix_scope plan xs ok valid
  obtain ⟨c,last,endRun,final⟩:=paid_ops_reached code guard bits R pay a bnd (prefixOps plan xs) f 0
    (fairNext colors bits (fairNext quota bits 0)) 0 (initial z) (fun o h=>cost o (ops o h) (by cases o <;> exact legalStep _ h))
    (fun o h=>step o (ops o h) (by cases o <;> exact legalStep _ h))
  rw [Nat.zero_add] at c
  exact ⟨c.trans (by simpa only [length] using priced_prefix plan xs a bnd),
    last,endRun,by simpa only [Nat.zero_add,prefix_arrival_count] using final⟩

end MatchingPTAS.Resources.Serial
