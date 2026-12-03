import MatchingPTAS.ResourceActualQuotas

/-! # From an individual physical arrival to a complete sequence of windows -/
namespace MatchingPTAS.Resources
variable {n : ℕ} {J W : Type}

inductive Op (J X : Type) where
  | boundary (j : J)
  | arrival (j : Option J) (x : X)

def entryOps {X : Type} (ids : List J) : List (Op J X) := ids.map Op.boundary

def oneTrace {X : Type} (pc : ClockPC J) : List X→List (Op J X)
  | []=>[]
  | x::xs=>.arrival (pc.current.map Prod.fst) x :: entryOps (afterOne pc).1 ++ oneTrace (afterOne pc).2 xs

def blockTrace {X : Type} : List (J×ℕ)→List X→List (Op J X)
  | [],xs=>xs.map (.arrival none)
  | (j,k)::tail,xs=>.boundary j:: (xs.take k).map (.arrival (some j)) ++ blockTrace tail (xs.drop k)

private theorem none_trace {X:Type} (xs : List X) :
    oneTrace (⟨none,[]⟩ : ClockPC J) xs = xs.map (.arrival none) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [oneTrace,afterOne,entryOps,ih]

private theorem positive_trace {X:Type} (j:J) (r : List (J×ℕ)) (pref : List X) (k : ℕ) (h : pref.length=k+1)
    (xs : List X) :
    oneTrace ⟨some (j,k),r⟩ (pref++xs) =
      pref.map (.arrival (some j)) ++ entryOps (advance r).1 ++ oneTrace (advance r).2 xs := by
  induction k generalizing pref with
  | zero=>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
    simp [oneTrace,afterOne]
  | succ k ih=>
    cases pref with
    | nil=>simp at h
    | cons x a=>
      have ha : a.length=k+1 := by simpa using h
      simp only [List.cons_append,oneTrace,afterOne,Option.map_some,entryOps,List.map_nil,List.nil_append,
        List.map_cons,List.cons_append]
      rw [ih a ha];rfl

/-- The two traces are identical even at zero windows or when the final
positive window consumes the last record. -/
theorem clock_trace {X : Type} (r : List (J×ℕ)) (xs : List X) (fits : (r.map Prod.snd).sum≤xs.length) :
    entryOps (advance r).1 ++oneTrace (advance r).2 xs = blockTrace r xs := by
  induction r generalizing xs with
  | nil=>exact none_trace xs
  | cons q r ih=>
    obtain ⟨j,k⟩ := q
    cases k with
    | zero=>
      simp only [advance,entryOps,List.map_cons,List.cons_append,blockTrace,List.take_zero,List.map_nil,
        List.drop_zero,List.nil_append,List.cons.injEq,true_and]
      exact ih xs (by simpa using fits)
    | succ k=>
      have bound : (k+1)+(r.map Prod.snd).sum≤xs.length := by simpa using fits
      have size : (xs.take (k+1)).length=k+1 := by simp [Nat.min_eq_left (show k+1≤xs.length by omega)]
      have rest := ih (xs.drop (k+1)) (by simp;omega)
      have pieces:=positive_trace j r (xs.take (k+1)) k size (xs.drop (k+1))
      rw [List.take_append_drop] at pieces
      simp only [advance,entryOps,List.map_cons,List.map_nil,List.cons_append,List.nil_append,blockTrace,
        List.cons.injEq,true_and]
      rw [pieces,List.append_assoc,rest]

noncomputable def evalOps (pr : QuotaProgram n J W) (q : PMF W) : List (Op J (Record n))→PMF W
  | []=>q
  | .boundary j::ops=>evalOps pr (q.bind (pr.enter j)) ops
  | .arrival j x::ops=>evalOps pr (q.bind (fun w=>pr.offer j w x)) ops

theorem eval_append (pr : QuotaProgram n J W) (q : PMF W) (xs ys : List (Op J (Record n))) :
    evalOps pr q (xs++ys)=evalOps pr (evalOps pr q xs) ys := by
  induction xs generalizing q with
  | nil=>rfl
  | cons x xs ih=>cases x <;> exact ih _

private theorem eval_entries (pr : QuotaProgram n J W) (q : PMF W) (ids : List J) :
  evalOps pr q (entryOps ids)=atEntries pr.enter q ids := by
  induction ids generalizing q with
  | nil=>rfl
  | cons x xs ih=>exact ih _

private theorem at_entries_bind {α : Type} (pr : QuotaProgram n J W) (ids : List J) (f : α→PMF W) (q : PMF α) :
    (q.bind (fun x=>atEntries pr.enter (f x) ids))=atEntries pr.enter (q.bind f) ids := by
  induction ids generalizing f with
  | nil=>rfl
  | cons j ids ih=>
    simp only [atEntries,PMF.bind_bind];exact ih _

private theorem fold_payload (pr : QuotaProgram n J W) (law : PMF (List (J×ℕ))) (pc : ClockPC J)
    (q : PMF W) (xs : List (Record n)) :
    ((quotaMachine pr law).read (q.map (fun w=>(pc,w))) xs).bind (quotaMachine pr law).finish =
      (evalOps pr q (oneTrace pc xs)).bind pr.finish := by
  induction xs generalizing pc q with
  | nil=>simp [OnePass.read,PMF.bind_map,Function.comp_def,oneTrace,evalOps,quotaMachine]
  | cons x xs ih=>
    let a:=afterOne pc
    let raw:=q.bind (fun w=>pr.offer (pc.current.map Prod.fst) w x)
    have next :
      ((q.map (fun w=>(pc,w))).bind (fun st=>(quotaMachine pr law).step st x)) =
        (atEntries pr.enter raw a.1).map (fun w=>(a.2,w)) := by
      simp only [quotaMachine,PMF.bind_map,Function.comp_def,a,raw,PMF.map_bind,←at_entries_bind]
    change (((quotaMachine pr law).read _ xs).bind _)=_
    dsimp only [];erw [next,ih];simp only [oneTrace,evalOps,eval_append,eval_entries];rfl

private theorem read_initial_bind {α : Type} (M : OnePass n) (xs : List (Record n)) (q : PMF α) (f : α→PMF M.State) :
    M.read (q.bind f) xs = q.bind (fun x=>M.read (f x) xs) := by
  induction xs generalizing f with
  | nil=>rfl
  | cons x xs ih=>
    simp only [OnePass.read,List.foldl_cons,PMF.bind_bind] at *
    exact ih _

private theorem bind_on_support {α β : Type} (q : PMF α) (f g : α→PMF β)
    (h : ∀a∈q.support,f a=g a) : q.bind f=q.bind g := by
  ext o
  simp only [PMF.bind_apply]
  apply tsum_congr;intro x
  by_cases hit : x∈q.support
  · rw [h x hit]
  · have z : q x=0 := by simpa [PMF.mem_support_iff] using hit
    rw [z];simp

/-- Pre-drawing the independent quota list and using the one-record clock
has exactly the block interpreter's complete output PMF. -/
theorem quota_clock_output (pr : QuotaProgram n J W) (ss : List (J×Request)) (xs : List (Record n)) :
    let law:=drawPlan xs.length ss
    let M:=quotaMachine pr law
    (M.read M.start xs).bind M.finish = law.bind (fun plan=>(evalOps pr pr.start (blockTrace plan xs)).bind pr.finish) := by
  intro law M
  change ((M.read (law.bind _) xs).bind _) = _
  erw [read_initial_bind M xs,PMF.bind_bind]
  apply bind_on_support
  intro p hp
  erw [fold_payload,←eval_entries,←eval_append,clock_trace p xs (drawnPlan_spec ss xs.length p hp).2]

end MatchingPTAS.Resources
