import MatchingPTAS.CausalPhysicalExposure

/-! One common probability space for all chronological fault events. It
retains every immutable private original-edge field and the full physical
history, including all pre- and post-operation frames, votes, and replays. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical
variable {n k cap b m : ℕ}

abbrev Master (n k cap b m D : ℕ) := (Fin m→EdgeTicket k D)×FullHistory n k cap b

def finishMaster (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (t : Fin m→EdgeTicket k D) (st : Position n k cap b) : PMF (Master n k cap b m D) :=
  (orderKernel st.2).bind (fun xs=>(staticTail c guard D id t (PMF.pure st.1) xs).map (fun f=>(t,f)))

def masterLaw (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b)) (guard : Frame n k cap b→Bool)
    (ss : List (Window k×Request)) (G : GraphInput n) (id : Edge n↪Fin m) (D : ℕ) : PMF (Master n k cap b m D) :=
  (independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)).bind fun t=>
    (tracedStart colors guard).bind fun h=>(physicalRequests c guard D id t ss (h,G.records)).bind (finishMaster c guard D id t)

theorem master_projection (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (ss : List (Window k×Request)) (G : GraphInput n) (id : Edge n↪Fin m)
    (spec : Extraction k b) (r : ℝ) :
    (masterLaw c colors guard ss G id (stageMax ss)).map (fun z=>fullSample c spec G r z.2)=traceSampleLaw c colors guard ss G spec r := by
  let D:=stageMax ss
  let ids:=fun (x : Record n)=>id x.edge
  have close (t : Fin m→EdgeTicket k D) (f : FullHistory n k cap b) (rows : Finset (Record n))
      (cmd : List (Window k×Request)) :
      let op:=fun w h xs=>staticCell c guard D id t w (PMF.pure h) xs
      let eof:=fun h xs=>staticTail c guard D id t (PMF.pure h) xs
      stepKernel ids op eof cmd f rows=(stateBefore ids op cmd f rows).bind (fun y=>(orderKernel y.2).bind (eof y.1)):=by
    intro op eof
    induction cmd generalizing f rows with
    | nil=>simp [stepKernel,stateBefore,PMF.pure_bind]
    | cons u xs ih=>obtain ⟨w,q⟩:=u
                    simp only [stepKernel,stateBefore,PMF.bind_bind,ih]
  rw [physical_window_kernel c colors guard ss G id spec r]
  simp only [masterLaw,finishMaster,PMF.map_bind,PMF.map_comp,Function.comp_def]
  congr 1;funext t
  let op:=fun w h xs=>staticCell c guard D id t w (PMF.pure h) xs
  let eof:=fun h xs=>staticTail c guard D id t (PMF.pure h) xs
  have a (w) (q : PMF (FullHistory n k cap b)) (xs) : staticCell c guard D id t w q xs=q.bind (fun s=>op w s xs):=by
    simp only [op,staticCell,staticRun,PMF.pure_bind]
  have b (q : PMF (FullHistory n k cap b)) (xs) : staticTail c guard D id t q xs=q.bind (fun s=>eof s xs):=by
    simp only [eof,staticTail,staticRun,PMF.pure_bind]
  rw [funext (fun w=>funext (fun q=>funext (a w q))),funext (fun q=>funext (b q)),actual_states,PMF.map_bind]
  congr 1;funext h
  rw [close t h G.records ss,PMF.map_bind]
  congr 1;funext y
  rw [PMF.map_bind]
  simp only [PMF.pure_bind,eof]

theorem initial_ready (colors : PMF (Vector (Finset (Fin n)) b)) (guard : Frame n k cap b→Bool)
    (G : GraphInput n) (cut : ℕ) (h : FullHistory n k cap b) (yes : h∈(tracedStart colors guard).support) :
    blank cut h ∧ consumed G (h,G.records) := by
  obtain ⟨χ,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp yes
  let f : Frame n k cap b:=emptyFrame χ
  have initial (Q : Record n→Prop) : AllRows Q f:=by
    intro j
    simp [f,emptyFrame,Box.rows,fields]
  by_cases ok : guard f
  · constructor
    · intro v eq j _;simp [←show f=emptyFrame χ from rfl,ok] at eq
      subst v;simp [f,emptyFrame]
    · refine ⟨Finset.Subset.rfl,?_⟩
      intro v eq;simp [←show f=emptyFrame χ from rfl,ok] at eq
      subst v;exact initial _
  · constructor
    · intro v eq;simp [←show f=emptyFrame χ from rfl,ok] at eq
    · refine ⟨Finset.Subset.rfl,?_⟩
      intro v eq;simp [←show f=emptyFrame χ from rfl,ok] at eq

theorem master_cut (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (early late : List (Window k×Request)) (G : GraphInput n) (id : Edge n↪Fin m)
    (D : ℕ) (j : Fin k)
    (cold : ∀w∈early.map Prod.fst,∀u : Fin k,j.val≤u.val→freezer w≠some (c.group u)) :
    let full:=independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)
    let col:=dates D m (c.prefixRates j)
    let past:=fun t h=>physicalRequests c guard D id t early (h,G.records)
    let finish:=fun t s=>(physicalRequests c guard D id t late s).bind (finishMaster c guard D id t)
    masterLaw c colors guard (early++late) G id D=
      (tracedStart colors guard).bind (fun h=>full.bind (fun t=>(past t h).bind (fun s=>
        col.bind (fun v=>finish (patchField t j v) s)))) := by
  intro full col past finish
  unfold masterLaw
  rw [PMF.bind_comm]
  apply supported_bind;intro h hh
  have clear:=(initial_ready colors guard G j.val h hh).1
  have body :=
    later_column c guard id j.val j le_rfl early cold h clear G.records finish (D:=D)
  change full.bind (fun t=>(physicalRequests c guard D id t (early++late) (h,G.records)).bind (finishMaster c guard D id t))=_
  calc
    _=full.bind (fun t=>(past t h).bind (finish t)):=by
      congr 1;funext t;rw [requests_append,PMF.bind_bind]
    _=_:=body

end MatchingPTAS.CausalCall
