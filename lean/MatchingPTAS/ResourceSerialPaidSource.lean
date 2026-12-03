import MatchingPTAS.ResourceSerialTrailSource

namespace MatchingPTAS.Resources.Serial
variable {n k cap b c r : ℕ}

def validOp (P : Record n→Prop) (o : Operation n k) := ∀w x,o=.arrival w x→P x

theorem valid_blocks (P : Record n→Prop) (plan : List (Window k×ℕ)) (xs : List (Record n))
    (valid : ∀x∈xs,P x) : ∀o∈blockTrace plan xs,validOp P o := by
  induction plan generalizing xs with
  | nil=>
    intro o ho w x eq
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ho
    cases eq;exact valid _ hz
  | cons a plan ih=>
    obtain ⟨g,m⟩:=a
    intro o ho
    simp only [blockTrace,List.mem_cons,List.mem_append] at ho
    rcases ho with (rfl | ho) | ho
    · intro w x eq;cases eq
    · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ho
      intro w x eq;cases eq;exact valid _ ((List.take_sublist m xs).subset hy)
    · exact ih _ (fun e h=>valid e ((List.drop_sublist m xs).subset h)) o ho

theorem paid_ops_source (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (tape : WordTape r)
    (P : Record n→Prop) (pay : Option (Frame n k cap b)→Operation n k→ℕ)
    (a bnd : ℕ) (opcost : ∀s,FrameInvariant P guard s→∀o,validOp P o→pay s o≤o.cost a bnd)
    (ops : List (Operation n k)) (s : Option (Frame n k cap b)) (i spent : ℕ)
    (start : FrameInvariant P guard s) (good : ∀o∈ops,validOp P o) :
    let meter:=paidOps code guard tape pay ops s i spent
    meter.2≤spent+(ops.map (Op.cost a bnd)).sum ∧ ∀f,meter.1.out=some f→FrameInvariant P guard f := by
  induction ops generalizing s i spent with
  | nil=>simp [paidOps,start]
  | cons o os ih=>
    let r:=trail (frameAction code guard o s) tape i
    let bill:=spent+pay s o
    have input:=good o List.mem_cons_self
    have bound:=opcost s start o input
    cases d:r.out with
    | none=>
      simp only [paidOps,show (trail (frameAction code guard o s) tape i).out=none from d,List.map_cons,List.sum_cons]
      exact ⟨by omega,by simp⟩
    | some v=>
      have now:=step_source code guard P o s v tape i start input d
      obtain ⟨q,valid⟩:=ih v r.next bill now (fun j h=>good j (List.mem_cons_of_mem _ h))
      simp only [paidOps,show (trail (frameAction code guard o s) tape i).out=some v from d,List.map_cons,List.sum_cons]
      exact ⟨q.trans (by dsimp [bill];omega),valid⟩

theorem paid_pass_source (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (xs : List (Record n)) (tape : WordTape r) (P : Record n→Prop) (inputs : ∀x∈xs,P x)
    (pay : Option (Frame n k cap b)→Operation n k→ℕ) (eof : Frame n k cap b→ℕ)
    (a bnd e : ℕ) (opcost : ∀s,FrameInvariant P guard s→∀o,validOp P o→pay s o≤o.cost a bnd)
    (endcost : ∀s,guard s=true→AllRows P s→eof s≤e) :
    (paidPhysical code guard colors ss xs tape pay eof).2≤xs.length*a+ss.length*bnd+e := by
  let bound:=(xs.length*a+ss.length*bnd+e)
  have after {A B : Type} (t : Trail A) (fn : A→ℕ→Trail B×ℕ) (each : ∀a i,(fn a i).2≤bound) :
      (paidBind t fn).2≤bound:=by cases h:t.out with
                                 | none=>simp [paidBind,h]
                                 | some a=>simpa only [paidBind,h] using each a t.next
  apply after;intro plan _
  apply after;intro z i
  by_cases h:plan.length=ss.length
  · let start:Frame n k cap b:=emptyFrame z
    let s:=if guard start then some start else none
    have valid : FrameInvariant P guard s:=by
      dsimp [s];split
      · refine ⟨by assumption,?_⟩;intro j;simp [start,emptyFrame,fields,Box.rows]
      · trivial
    let q:=paidOps code guard tape pay (blockTrace plan xs) s i 0
    obtain ⟨work,last⟩:=paid_ops_source code guard tape P pay a bnd opcost (blockTrace plan xs) s i 0 valid (valid_blocks P _ _ inputs)
    rw [trace_cost,h,Nat.zero_add] at work
    have final : (q.1.out.join.map eof).getD 0≤e:=by
      cases hit:q.1.out with
      | none=>simp
      | some f=>
        cases f with
        | none=>simp
        | some s=>
          obtain ⟨ok,source⟩:=last _ hit
          simpa using endcost s ok source
    simpa only [paidBody,if_pos h] using Nat.add_le_add work final
  · simp [paidBody,h]

end MatchingPTAS.Resources.Serial
