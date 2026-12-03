import MatchingPTAS.CausalColorHistory
import MatchingPTAS.SamplingLiveWindow

/-! Moving the unused rows of the outer coloring past a fixed calendar
prefix. Replays, frozen ticket decisions, and both sides of every journal
entry are carried along, even on stopped executions. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b m : ℕ}

def fixedColor (χ : Vector (Finset (Fin n)) b) (h : FullHistory n k cap b) :=
  ∀s,h.current=some s→s.colors=χ

theorem kept_color (c : CopyCode n k cap b) (D : ℕ) (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D)
    (χ : Vector (Finset (Fin n)) b) (causal : readsEarlier (c.candidate χ))
    (ops : List (Op (Window k) (Record n))) (h y : FullHistory n k cap b) (before : fixedColor χ h)
    (run : y∈(ticketOps c shapeGuard D id tab ops h).support) : fixedColor χ y := by
  intro v hv
  cases start : h.current with
  | none=>rw [stopped_persists c shapeGuard D id tab ops h y start run] at hv;contradiction
  | some s=>
    have init : samePrefix 0 s s.boxes h := by
      intro f hf;rw [start] at hf;cases hf;exact ⟨rfl,fun j before=>False.elim (by omega)⟩
    have pre : ∀op∈ops,preservesPrefix c 0 op := by
      intro op _;cases op <;> simp [preservesPrefix]
    have yes:=unchanged_prefix_slots c shapeGuard D 0 id tab s (before s start ▸ causal)
      ops pre s.boxes h y init run v hv
    exact yes.1.trans (before s start)

def colorRead (c : CopyCode n k cap b) (χ ψ : Vector (Finset (Fin n)) b) : Op (Window k) (Record n)→Prop
  | .boundary w=>∀f : Frame n k cap b,f.colors=χ → entryReads c f ψ w
  | .arrival w x=>∀f : Frame n k cap b,f.colors=χ → groupReads c f ψ x w

theorem repainted_prefix (c : CopyCode n k cap b) (D cut : ℕ) (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D)
    (χ ψ : Vector (Finset (Fin n)) b) (causal : readsEarlier (c.candidate χ))
    (previous : ∀j : Fin k,j.val<cut→c.candidate χ j=c.candidate ψ j)
    (ops : List (Op (Window k) (Record n)))
    (cold : ∀op∈ops,noLaterActivation c cut op) (reads : ∀op∈ops,colorRead c χ ψ op)
    (h : FullHistory n k cap b) (start : fixedColor χ h) (untrained : blank cut h) :
    (ticketOps c shapeGuard D id tab ops h).map (historyColors ψ)=
      ticketOps c shapeGuard D id tab ops (historyColors ψ h) := by
  induction ops generalizing h with
  | nil=>simp [ticketOps,fixedOps,PMF.pure_map]
  | cons op rest ih=>
    let tick:=fun op h=>match op with
      | Op.boundary w=>tracedOp c shapeGuard (.boundary w) h
      | .arrival w x=>ticketArrival c shapeGuard D (.arrival w x) h (tab (id x.edge))
    have go (a : FullHistory n k cap b) : ticketOps c shapeGuard D id tab (op::rest) a=
        (tick op a).bind (ticketOps c shapeGuard D id tab rest) := by cases op <;> rfl
    have one (a : FullHistory n k cap b) : ticketOps c shapeGuard D id tab [op] a=tick op a := by
      cases op <;> simp [ticketOps,keyOp,fixedOps,tick]
    have law : (tick op h).map (historyColors ψ)=tick op (historyColors ψ h) := by
      cases op with
      | boundary w=>exact recolor_boundary c w h ψ (fun f hf=>reads _ List.mem_cons_self f (start f hf))
      | arrival w x=>
        apply recolor_arrival
        · intro f hf j active bits
          have early : j.val<cut := lt_of_not_ge (fun late=>active (untrained f hf j late))
          rw [start f hf,previous j early]
        · exact fun f hf=>reads _ List.mem_cons_self f (start f hf)
    rw [go,go,PMF.map_bind,←law,PMF.bind_map]
    rw [←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind]
    congr 1;funext y hy
    have before:=kept_color c D id tab χ causal [op] h y start ((one h).symm ▸ hy)
    apply ih (fun op h=>cold op (List.mem_cons_of_mem _ h)) (fun op h=>reads op (List.mem_cons_of_mem _ h)) y before
    cases op with
    | boundary w=>exact blank_entry c shapeGuard cut w h y untrained (cold _ List.mem_cons_self) hy
    | arrival w x=>exact blank_record c shapeGuard D cut w x h y untrained _ hy

end MatchingPTAS.CausalCall
