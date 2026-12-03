import MatchingPTAS.CausalPriceVisit
import MatchingPTAS.CausalTerminalArchive
import MatchingPTAS.SamplingFrozenGate

/-! Earlier slot prefixes are stable throughout a group's training and
its full suffix. The master visit recovers both the physical earlier
archive and the outer matching subgraph from the same final bank. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength
open scoped Classical
variable {O I W n cap m D : ℕ} {τ : ℚ}

private theorem freeze_owner {k : ℕ} (w : Window k) (l : Fin k) (eq : freezer w=some l) : groupOfWindow w=l:=by
  cases w <;> simp [freezer] at eq
  exact eq

theorem ProgramRecipe.keeps_later (a : ProgramRecipe O I W τ) (unit : Record n→ℕ) (j : Fin a.K) :
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    ∀w∈(a.finalPart g).map Prod.fst,∀l : Fin a.K,l.val<j.val+1→freezer w≠some (c.group l) := by
  intro c g w hw l old eq
  have owner:=freeze_owner w _ eq
  have cmp:=a.later_owner g w hw;rw [owner] at cmp
  exact Nat.not_lt_of_ge (show (c.group l).val≤g.val from Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega : l.val≤j.val))) cmp

theorem ProgramRecipe.keeps_previous (a : ProgramRecipe O I W τ) (unit : Record n→ℕ) (j : Fin a.K) (q : ℚ) (den : ℕ→ℕ) (N : ℕ) :
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    let rest:=trainRequests g q den N++[(.freeze g N,.boundary)]++a.finalPart g
    ∀w∈rest.map Prod.fst,∀l : Fin a.K,l.val<g.val→freezer w≠some (c.group l) := by
  intro c g rest w hw l before
  have lower : (c.group l).val<g.val:=(Nat.div_mul_le_self l.val (priceSlots W τ)).trans_lt before
  simp only [rest,List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with (train|rfl)|later
  · rw [train_cold g q den N w train];simp
  · intro eq;have same:=Option.some.inj eq;exact Nat.lt_irrefl _ (same ▸ lower)
  · exact a.keeps_later unit j w later l (by have : g.val≤j.val:=Nat.div_mul_le_self _ _;omega)

theorem GroupVisit.following (G : GraphInput n) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m) (pre late : List (Window k×Request)) (g : Fin k)
    (q : ℚ) (den : ℕ→ℕ) (N : ℕ) (z : Master n k cap b m D)
    (v : GroupVisit G c colors guard id pre late g q den N z) :
    let body:=trainRequests g q den N++[(.freeze g N,.boundary)]
    v.installed∈(physicalRequests c guard D id z.1 body v.start).support ∧
    z∈((physicalRequests c guard D id z.1 (body++late) v.start).bind (finishMaster c guard D id z.1)).support := by
  intro body
  have go : v.installed∈(physicalRequests c guard D id z.1 body v.start).support:=by
    rw [show body=_ from rfl,requests_append];exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v.trained,v.training,v.freeze⟩
  refine ⟨go,?_⟩
  rw [requests_append,PMF.bind_bind]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v.installed,go,v.finish⟩

theorem visit_prefixes (a : ProgramRecipe O I W τ) (unit : Record n→ℕ) (G : GraphInput n)
    (colors : PMF (Vector (Finset (Fin n)) a.B)) (guard : Frame n a.K cap a.B→Bool)
    (id : Edge n↪Fin m) (j old : Fin a.K) (q : ℚ) (den : ℕ→ℕ) (N : ℕ)
    (z : Master n a.K cap a.B m D) (last : Frame n a.K cap a.B) :
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    ∀v : GroupVisit G c colors guard id (a.initialPart g) (a.finalPart g) g q den N z,
    old.val≤g.val → z.2.current=some last → (∀l : Fin a.K,isStopped last.boxes[l.val]=false) →
    ∃entry term,v.start.1.current=some entry ∧ v.installed.1.current=some term ∧
      fixedReference c D g.val entry id z.1 v.start.2=prefixGraph last.boxes g.val ∧
      fixedReference c D old.val entry id z.1 v.start.2=prefixGraph last.boxes old.val ∧
      term.colors=entry.colors ∧ (∀x,frozenGate c term D id z.1 j x=frozenGate c entry D id z.1 j x) ∧
      v.installed.2⊆v.start.2 := by
  intro c g v le alive boxes
  have ⟨body,all⟩:=v.following G c colors guard id (a.initialPart g) (a.finalPart g) g q den N z
  let train:=trainRequests g q den N++[(.freeze g N,.boundary)]
  let rest:=train++a.finalPart g
  have keep:=a.keeps_previous (cap:=cap) unit j q den N
  obtain ⟨_,_,_,_,full⟩:=calendar_tail_witness c guard id z.1 rest v.start z all
  obtain ⟨_,_,_,_,endPath⟩:=calendar_tail_witness c guard id z.1 (a.finalPart g) v.installed z v.finish
  cases on : v.start.1.current with
  | none=>exact False.elim (by have eq:=(stopped_persists c guard D id z.1 _ _ _ on full).symm.trans alive;contradiction)
  | some entry=>
    cases done : v.installed.1.current with
    | none=>exact False.elim (by have eq:=(stopped_persists c guard D id z.1 _ _ _ done endPath).symm.trans alive;contradiction)
    | some term=>
      have oldRef:=terminal_prefix_graph c guard id z.1 old rest (fun w hw l hl=>keep w hw l (hl.trans_le le))
        v.start entry last on (a.causal_candidates unit entry.colors) z alive boxes all
      have fresh:=terminal_prefix_graph c guard id z.1 g rest keep v.start entry last on (a.causal_candidates unit entry.colors) z alive boxes all
      obtain ⟨p,marks,unread,run⟩:=calendar_prefix_witness c guard id z.1 train v.start v.installed body
      have holds (op) (inP : op∈p.1) : preservesPrefix c g.val op:=by
        apply calendar_frozen c g.val id train (fun w hw=>keep w (by change w∈(train++a.finalPart g).map Prod.fst;rw [List.map_append];exact List.mem_append_left _ hw)) v.start.2 p marks [] op
        simpa using inP
      have start : samePrefix g.val entry entry.boxes v.start.1:=by intro f hf;rw [on] at hf;cases hf;exact ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
      have ps:=unchanged_prefix_slots c guard D g.val id z.1 entry (a.causal_candidates unit entry.colors) p.1 holds _ v.start.1 v.installed.1 start run term done
      exact ⟨entry,term,rfl,rfl,fresh.symm,oldRef.symm,ps.1,frozen_gate a unit j entry term id z.1 z.1 ps.1
        (fun l lt=>(ps.2 l lt).1) (fun _ _ _=>rfl), by rw [unread,←prefix_unread id train v.start.2 p marks];exact sdiff_subset⟩

end MatchingPTAS.CausalCall
