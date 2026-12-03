import MatchingPTAS.CausalWindowState
import MatchingPTAS.CausalProspectiveRows
import MatchingPTAS.ResourceProvenance

/-! Every stored or replayable physical record at a window boundary is
an original already consumed before that boundary. Consequently current
replay sources and future original labels use disjoint date coordinates. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b m : ℕ}

def labelsIn (P : Record n→Prop) (h : FullHistory n k cap b) : Prop :=
  ∀s,h.current=some s → AllRows P s

private theorem enlarge (P Q : Record n→Prop) (h : FullHistory n k cap b)
    (source : labelsIn P h) (le : ∀x,P x→Q x) : labelsIn Q h := by
  intro s eq j
  exact ⟨fun x hx=>le _ ((source s eq j).1 x hx),fun x hx=>le _ ((source s eq j).2 x hx)⟩

private theorem enter_labels (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (w : Window k)
    (h y : FullHistory n k cap b) (P : Record n→Prop) (old : labelsIn P h)
    (go : y∈(tracedOp c guard (.boundary w) h).support) : labelsIn P y := by
  intro t ht
  have obs : y.current∈(opStep (copyProgram c (PMF.pure h.colors) guard) (.boundary w) h.current).support := by
    rw [←traced_op_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,go,rfl⟩
  rw [ht] at obs
  cases eq : h.current with
  | none=>simp [eq,opStep,copyProgram] at obs
  | some s=>
    rw [eq] at obs
    obtain ⟨v,hv,same⟩:=(PMF.mem_support_map_iff _ _ _).mp obs
    by_cases pass : guard v <;> simp [pass] at same
    subst v
    exact entry_rows c w s (old s eq) _ hv

private theorem offer_labels (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (w : Option (Window k)) (x : Record n) (h y : FullHistory n k cap b) (P : Record n→Prop)
    (old : labelsIn P h) (valid : P x) (field : EdgeTicket k D)
    (go : y∈(ticketArrival c guard D (.arrival w x) h field).support) : labelsIn P y := by
  intro t ht
  cases eq : h.current with
  | none=>simp [ticketArrival,eq] at go;subst y;simp [recordEvent] at ht
  | some s=>
    let bits:=voteBits (c.candidate s.colors) s.policies x (fun j=>takeField D s.policies x j (field j))
    let v:=applyPhysical c w s bits x
    have same : y=recordEvent h (.arrival w x) [] (some bits) (if guard v then some v else none):=
      by simpa only [ticketArrival,eq,PMF.mem_support_pure_iff] using go
    subst y
    change (if guard v then some v else none)=some t at ht
    by_cases pass : guard v <;> simp [pass] at ht
    subst t;exact arrival_rows c w s (old s eq) bits x valid

theorem prefix_labels (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (t : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n))) (P : Record n→Prop)
    (valid : ∀x∈offeredRows ops,P x) (h y : FullHistory n k cap b) (old : labelsIn P h)
    (go : y∈(fixedOps (tracedOp c guard) (ticketArrival c guard D) t (ops.map (keyOp id)) h).support) : labelsIn P y := by
  induction ops generalizing h with
  | nil=>simp [fixedOps] at go;subst y;exact old
  | cons op ops ih=>
    cases op with
    | boundary w=>
      obtain ⟨z,hz,hout⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
      exact ih valid z (enter_labels c guard w h z P old hz) hout
    | arrival w x=>
      obtain ⟨z,hz,hout⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
      exact ih (fun v hv=>valid v (List.mem_cons_of_mem _ hv)) z
        (offer_labels c guard D w x h z P old (valid x List.mem_cons_self) _ hz) hout

private theorem window_labels (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (t : Fin m→EdgeTicket k D) (w : Window k) (xs : List (Record n)) (P : Record n→Prop)
    (valid : ∀x∈xs,P x) (h y : FullHistory n k cap b) (old : labelsIn P h)
    (go : y∈(staticCell c guard D id t w (PMF.pure h) xs).support) : labelsIn P y := by
  let ops : List (Op (Window k) (Record n)):=.boundary w::xs.map (.arrival (some w))
  have rows : offeredRows ops=xs := by
    change offeredRows (xs.map (.arrival (some w)))=xs
    have all (q : List (Record n)) : offeredRows (q.map (.arrival (some w)))=q:=by
      induction q <;> simp_all [offeredRows]
    exact all xs
  apply prefix_labels c guard D id t ops P (rows ▸ valid) h y old
  simpa only [staticCell,staticRun,PMF.pure_bind] using go

theorem before_unread (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (t : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (G : GraphInput n) (U : Finset (Record n))
    (valid : U⊆G.records) (h : FullHistory n k cap b) (old : labelsIn (fun x=>x∈G.records \ U) h)
    (y : FullHistory n k cap b × Finset (Record n))
    (go : y∈(stateBefore (fun x=>id x.edge) (fun w s xs=>staticCell c guard D id t w (PMF.pure s) xs) ss h U).support) :
    y.2⊆U ∧ labelsIn (fun x=>x∈G.records \ y.2) y.1 := by
  induction ss generalizing h U with
  | nil=>simp [stateBefore] at go;subst y;exact ⟨Subset.rfl,old⟩
  | cons z ss ih=>
    obtain ⟨w,req⟩:=z
    obtain ⟨mask,_,ord⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
    obtain ⟨xs,hxs,visit⟩:=(PMF.mem_support_bind_iff _ _ _).mp ord
    obtain ⟨f,hf,rem⟩:=(PMF.mem_support_bind_iff _ _ _).mp visit
    let picked:=markedSubset (fun (x : Record n)=>id x.edge) U mask
    have order : xs∈PrefixOrders.orders picked:=(PMF.mem_support_uniformOfFinset_iff _ _).mp hxs
    have inSet (x) (hx : x∈xs) : x∈picked:=PrefixOrders.order_set order ▸ List.mem_toFinset.mpr hx
    have adm (x) (hx : x∈xs) : x∈G.records \ (U \ picked):=
      mem_sdiff.mpr ⟨valid (mem_filter.mp (inSet x hx)).1,fun a=>(mem_sdiff.mp a).2 (inSet x hx)⟩
    have prev:=enlarge _ (fun x=>x∈G.records \ (U \ picked)) h old (fun _ hx=>mem_sdiff.mpr
      ⟨(mem_sdiff.mp hx).1,fun no=>(mem_sdiff.mp hx).2 (mem_sdiff.mp no).1⟩)
    have next:=ih (U \ picked) (sdiff_subset.trans valid) f (window_labels c guard D id t w xs _ adm h f prev hf) rem
    exact ⟨next.1.trans sdiff_subset,next.2⟩

private theorem nodupErased {A : Type} [BEq A] [LawfulBEq A] (xs : List A) : xs.eraseDups.Nodup := by
  cases xs with
  | nil=>simp
  | cons x ys=>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨by simp, nodupErased _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ ys)

theorem actual_replay_sources (c : CopyCode n k cap b) (s : Frame n k cap b) (g : Fin k) (G : GraphInput n)
    (U : Finset (Record n)) (valid : U⊆G.records) (old : AllRows (fun x=>x∈G.records \ U) s)
    (ok : Record n→Bool) :
    let rows:=(visible c s g).filter ok
    (rows.map Record.edge).Nodup ∧ ∀x∈rows,∀y∈U,x.edge≠y.edge := by
  intro rows
  have member (x) (hx : x∈rows) : x∈G.records \ U := by
    have h: x∈sourceRows s.boxes:=(List.mem_filter.mp (List.mem_filter.mp hx).1).1
    obtain ⟨j,hj⟩:=(sourceRows_iff _ _).mp h
    exact (old j).1 _ hj
  have no : rows.Nodup:=((nodupErased _).filter _).filter _
  constructor
  · apply no.map_on
    intro x hx y hy eq;exact record_injective G (mem_sdiff.mp (member x hx)).1 (mem_sdiff.mp (member y hy)).1 eq
  · intro x hx y hy eq
    have hx':=mem_sdiff.mp (member x hx)
    exact hx'.2 (record_injective G hx'.1 (valid hy) eq ▸ hy)

end MatchingPTAS.CausalCall
