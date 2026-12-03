import MatchingPTAS.CausalTicketExecution

/-! One joint execution exposes the entire immutable private ticket table
before the original order, clock plan, replay samples and public colors.
Forgetting those private rows recovers the full observed-history law. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b m : ℕ}

def stageOfWindow : Window k → ℕ
  | .freeze _ i=>i
  | _=>0

def stageMax (ss : List (Window k × Request)) :=
  (ss.map (fun x=>stageOfWindow x.1)).foldr max 0

theorem window_bounded (ss : List (Window k × Request)) (w : Window k) (yes : w∈ss.map Prod.fst) :
    stageOfWindow w≤stageMax ss := by
  induction ss with
  | nil=>simp at yes
  | cons z ss ih=>
    rcases List.mem_cons.mp yes with rfl|later
    · exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

theorem encoded_keys (id : Edge n → Fin m) (ops tail : List (Op (Window k) (Record n))) :
    rowKeys ((ops++tail).map (keyOp id))=rowKeys (ops.map (keyOp id))++rowKeys (tail.map (keyOp id)) := by
  induction ops with
  | nil=>rfl
  | cons op ops ih=>cases op <;> simp only [List.cons_append,List.map_cons,keyOp,rowKeys,ih]

theorem keys_of_rows (id : Edge n → Fin m) (w : Option (Window k)) (xs : List (Record n)) :
    rowKeys ((xs.map (.arrival w)).map (keyOp id))=xs.map (fun x=>id x.edge) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,keyOp,rowKeys,ih]

theorem block_keys (id : Edge n → Fin m) (p : List (Window k × ℕ)) (xs : List (Record n)) :
    rowKeys ((blockTrace p xs).map (keyOp id))=xs.map (fun x=>id x.edge) := by
  induction p generalizing xs with
  | nil=>exact keys_of_rows id none xs
  | cons z p ih=>
    obtain ⟨j,c⟩:=z
    simp only [blockTrace,List.map_cons,keyOp,rowKeys,encoded_keys,keys_of_rows,ih,←List.map_append,List.take_append_drop]

theorem blocks_bounded (p : List (Window k × ℕ)) (xs : List (Record n)) (D : ℕ)
    (scheduled : ∀w∈p.map Prod.fst,stageOfWindow w≤D) :
    ∀op∈blockTrace p xs,withinStage D op := by
  induction p generalizing xs with
  | nil=>
    intro op hop;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hop;trivial
  | cons z p ih=>
    obtain ⟨j,c⟩:=z
    intro op hop
    rcases List.mem_cons.mp hop with rfl|later
    · have ok:=scheduled j List.mem_cons_self
      cases j <;> trivial
    · rcases List.mem_append.mp later with now|sub
      · obtain ⟨x,_,rfl⟩:=List.mem_map.mp now;trivial
      · exact ih _ (fun w hw=>scheduled w (List.mem_cons_of_mem _ hw)) op sub

private theorem start_bound (colors : PMF (Vector (Finset (Fin n)) b)) (guard : Frame n k cap b → Bool)
    (D : ℕ) (s : FullHistory n k cap b) (possible : s∈(tracedStart colors guard).support) : boundedHistory D s := by
  obtain ⟨χ,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp possible
  intro f eq j d someD
  by_cases good : guard (emptyFrame (k:=k) (cap:=cap) χ) <;> simp [good] at eq
  subst f
  simp [emptyFrame] at someD

private theorem bind_agree {α γ : Type} (q : PMF α) (f g : α → PMF γ)
    (same : ∀x∈q.support,f x=g x) : q.bind f=q.bind g := by
  ext y;simp only [PMF.bind_apply];apply tsum_congr;intro x
  by_cases h : x∈q.support
  · rw [same _ h]
  · simp [(q.apply_eq_zero_iff _).mpr h]

private theorem traced_restart (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool)
    (q : PMF (FullHistory n k cap b)) (ops : List (Op (Window k) (Record n))) :
    q.bind (fun h=>tracedOps c guard (PMF.pure h) ops)=tracedOps c guard q ops := by
  have aux {α : Type} (p : PMF α) (s : α → PMF (FullHistory n k cap b)) :
      p.bind (fun h=>tracedOps c guard (s h) ops)=tracedOps c guard (p.bind s) ops := by
    induction ops generalizing s with
    | nil=>rfl
    | cons op ops ih=>simp only [tracedOps,PMF.bind_bind];exact ih _
  rw [aux,PMF.bind_pure]

def eagerHistoryLaw (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n)
    (id : Edge n ↪ Fin m) :
    PMF ((Fin m → EdgeTicket k (stageMax ss)) × OriginalHistory n k cap b) :=
  let D:=stageMax ss
  (independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)).bind fun table=>
    G.uniformOrder.bind fun xs=>(drawPlan G.records.card ss).bind fun plan=>
      ((tracedStart colors guard).bind (fun start=>
        fixedOps (tracedOp c guard) (ticketArrival c guard D) table ((blockTrace plan xs).map (keyOp id)) start)).map
          (fun h=>(table,⟨xs,plan,h⟩))

theorem eager_full_projection (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n)
    (id : Edge n ↪ Fin m) :
    (eagerHistoryLaw c colors guard ss G id).map Prod.snd=originalHistoryLaw c colors guard ss G := by
  let D:=stageMax ss
  let rows:=independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)
  unfold eagerHistoryLaw originalHistoryLaw
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
  rw [PMF.bind_comm]
  apply bind_agree
  intro xs selected
  rw [PMF.bind_comm]
  apply bind_agree
  intro plan supported
  let ops:=blockTrace plan xs
  have legal : ∀op∈ops,withinStage D op := blocks_bounded _ _ _ (fun w hw=>window_bounded ss w
    ((drawnPlan_spec ss G.records.card plan supported).1 ▸ hw))
  have perm:=(G.uniformOrder_support _).mp selected
  have original (x : Record n) (hx : x∈xs) : x∈G.records:=Finset.mem_toList.mp (perm.mem_iff.mp hx)
  have simple : (xs.map (fun x=>id x.edge)).Nodup :=
    List.Nodup.map_on (fun x hx y hy eq=>record_injective G (original x hx) (original y hy) (id.injective eq))
      (perm.nodup_iff.mpr G.records.nodup_toList)
  have once : (rowKeys (ops.map (keyOp id))).Nodup := block_keys id _ _ ▸ simple
  let K:=fun table h=>fixedOps (tracedOp c guard) (ticketArrival c guard D) table (ops.map (keyOp id)) h
  have body : rows.bind (fun table=>(tracedStart colors guard).bind (K table))=tracedOps c guard (tracedStart colors guard) ops := by
    rw [PMF.bind_comm,←traced_restart]
    apply bind_agree
    intro st hit
    exact physical_deferred c guard D id ops st legal (start_bound colors guard D _ hit) once
  have fin:=congrArg (fun q : PMF (FullHistory n k cap b)=>q.map (fun h=>(⟨xs,plan,h⟩ : OriginalHistory n k cap b))) body
  simpa only [PMF.map_bind,D,ops,rows,K] using fin

end MatchingPTAS.CausalCall
