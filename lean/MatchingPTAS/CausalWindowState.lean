import MatchingPTAS.CausalWindowKernel

/-! The actual chronological windows can be stopped at any boundary to
expose the concrete past frame, not a distribution over candidate states. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical
variable {A J S T : Type} [DecidableEq A] {m : ℕ}

def stepKernel (ids : A→Fin m) (visit : J→S→List A→PMF S) (finish : S→List A→PMF T) :
    List (J×Request)→S→Finset A→PMF T
  | [],s,U=>(orderKernel U).bind (finish s)
  | (j,q)::ss,s,U=>
    (independentFields (fun _ : Fin m=>Resources.coin (requestFraction q))).bind (fun z=>
      let subset:=markedSubset ids U z
      (orderKernel subset).bind (fun xs=>(visit j s xs).bind (fun t=>stepKernel ids visit finish ss t (U \ subset))))

theorem actual_states (ids : A→Fin m) (visit : J→S→List A→PMF S) (finish : S→List A→PMF T)
    (ss : List (J×Request)) (q : PMF S) (U : Finset A) :
    windowKernel ids (fun j p xs=>p.bind (fun s=>visit j s xs)) (fun p xs=>p.bind (fun s=>finish s xs)) ss q U=
      q.bind (fun s=>stepKernel ids visit finish ss s U) := by
  induction ss generalizing q U with
  | nil=>exact PMF.bind_comm _ _ (fun xs s=>finish s xs)
  | cons u us ih=>
    rcases u with ⟨j,req⟩
    let field:=independentFields (fun _ : Fin m=>Resources.coin (requestFraction req))
    let K (z : Fin m→Bool) (s : S) :=
      let V:=markedSubset ids U z
      (orderKernel V).bind (fun xs=>(visit j s xs).bind (fun v=>stepKernel ids visit finish us v (U \ V)))
    change field.bind _=q.bind (fun s=>field.bind (fun z=>K z s))
    rw [←PMF.bind_comm field q K]
    congr 1;funext z
    let V:=markedSubset ids U z
    let after (xs : List A) (s : S):=(visit j s xs).bind (fun v=>stepKernel ids visit finish us v (U \ V))
    change (orderKernel V).bind _=q.bind (fun s=>(orderKernel V).bind (fun xs=>after xs s))
    rw [←PMF.bind_comm (orderKernel V) q after]
    congr 1;funext xs
    rw [ih,PMF.bind_bind]

def stateBefore (ids : A→Fin m) (visit : J→S→List A→PMF S) :
    List (J×Request)→S→Finset A→PMF (S×Finset A)
  | [],s,U=>PMF.pure (s,U)
  | (j,q)::ss,s,U=>
    (independentFields (fun _ : Fin m=>Resources.coin (requestFraction q))).bind (fun z=>
      let subset:=markedSubset ids U z
      (orderKernel subset).bind (fun xs=>(visit j s xs).bind (fun t=>stateBefore ids visit ss t (U \ subset))))

theorem state_split (ids : A→Fin m) (visit : J→S→List A→PMF S) (finish : S→List A→PMF T)
    (old fresh : List (J×Request)) (s : S) (U : Finset A) :
    stepKernel ids visit finish (old++fresh) s U=(stateBefore ids visit old s U).bind
      (fun past=>stepKernel ids visit finish fresh past.1 past.2) := by
  induction old generalizing s U with
  | nil=>simp [stateBefore,PMF.pure_bind]
  | cons u us ih=>rcases u with ⟨j,q⟩;simp only [List.cons_append,stepKernel,stateBefore,PMF.bind_bind,ih]

theorem physical_boundary {n k cap b : ℕ} (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (old fresh : List (Window k×Request)) (G : GraphInput n)
    (id : Edge n ↪ Fin m) (spec : Extraction k b) (r : ℝ) :
    let ss:=old++fresh
    let D:=stageMax ss
    let ids:=fun (x : Record n)=>id x.edge
    traceSampleLaw c colors guard ss G spec r=
      (independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)).bind (fun table=>
      let process:=fun j h xs=>staticCell c guard D id table j (PMF.pure h) xs
      let eof:=fun h xs=>staticTail c guard D id table (PMF.pure h) xs
      (tracedStart colors guard).bind (fun h=>(stateBefore ids process old h G.records).bind (fun past=>
        (stepKernel ids process eof fresh past.1 past.2).map (fullSample c spec G r)))) := by
  intro ss D ids
  rw [physical_window_kernel c colors guard ss G id spec r]
  congr 1;funext t
  let op:=fun j h xs=>staticCell c guard D id t j (PMF.pure h) xs
  let eof:=fun h xs=>staticTail c guard D id t (PMF.pure h) xs
  have start (j) (q : PMF (FullHistory n k cap b)) (xs) : staticCell c guard D id t j q xs=q.bind (fun s=>op j s xs):=by
    simp only [op,staticCell,staticRun,PMF.pure_bind]
  have endStep (q : PMF (FullHistory n k cap b)) (xs) : staticTail c guard D id t q xs=q.bind (fun s=>eof s xs):=by
    simp only [eof,staticTail,staticRun,PMF.pure_bind]
  rw [funext (fun j=>funext (fun q=>funext (start j q))),funext (fun q=>funext (endStep q)),actual_states,PMF.map_bind]
  congr 1;funext h
  rw [show ss=old++fresh from rfl,state_split,PMF.map_bind]
  simp only [PMF.pure_bind];rfl

end MatchingPTAS.CausalCall
