import MatchingPTAS.CausalDatedWitness

/-! Pure control intervals close and freeze their current group without
consuming any original record. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources EndpointSample PrefixOrders
open scoped Classical
variable {n k cap b m : ℕ}

private theorem zero_fields (m : ℕ) :
    independentFields (fun _ : Fin m=>Resources.coin 0)=PMF.pure (fun _=>false) := by
  have zero : Resources.coin 0=PMF.pure false:=by
    rw [calibrated_coin 0 le_rfl (by norm_num) 0 (by norm_num) (by norm_num)]
    apply PMF.ext;intro x;cases x <;> simp [sampleCoin,PMF.pure_apply]
  induction m with
  | zero=>simp only [independentFields];congr 1;funext i;exact Fin.elim0 i
  | succ m ih=>
    rw [independentFields]
    change ((Resources.coin 0).bind (fun x=>(independentFields (fun _ : Fin m=>Resources.coin 0)).map (fun y=>(Fin.cons x y : Fin (m+1)→Bool))))=_
    rw [ih,zero,PMF.pure_bind,PMF.pure_map]
    congr 1;funext i;exact Fin.cases rfl (fun _=>rfl) i

private theorem empty_order {A : Type} [DecidableEq A] : orderKernel (∅ : Finset A)=PMF.pure [] := by
  have un : orders (∅ : Finset A)={[]}:=by ext xs;simp [mem_orders]
  apply PMF.ext;intro xs;cases xs with
  | nil=>simp [orderKernel,un,PMF.pure_apply]
  | cons x xs=>simp [orderKernel,un,PMF.pure_apply]

theorem control_window (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (tab : Fin m→EdgeTicket k D) (w : Window k) (s : Position n k cap b) :
    physicalRequests c guard D id tab [(w,.boundary)] s=
      (tracedOp c guard (.boundary w) s.1).map (fun f=>(f,s.2)) := by
  have empty : markedSubset (fun (x : Record n)=>id x.edge) s.2 (fun _=>false)=∅:=by simp [markedSubset]
  simp [physicalRequests,stateBefore,requestFraction,zero_fields,empty,empty_order,staticCell,staticRun,keyOp,fixedOps,PMF.pure_bind,PMF.map,Function.comp_def]

theorem control_witness (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (tab : Fin m→EdgeTicket k D) (w : Window k) (s out : Position n k cap b)
    (seen : out∈(physicalRequests c guard D id tab [(w,.boundary)] s).support) :
    out.2=s.2 ∧ out.1∈(tracedOp c guard (.boundary w) s.1).support := by
  rw [control_window] at seen
  obtain ⟨f,yes,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp seen
  exact ⟨rfl,yes⟩

end MatchingPTAS.CausalCall
