import MatchingPTAS.CausalPriceVisit
import MatchingPTAS.CausalVisitFields

/-! The elapsed edge set fed to the terminal inner series is the exact
set of originals already consumed at its marking boundary. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength PrefixOrders
open scoped Classical
variable {n k cap b m D : ℕ}

private theorem mark_iff (g : Fin k) (e : PhysicalEvent n k cap b) :
    isMark g e=true ↔ e.step=.boundary (.mark g):=by
  cases h:e.step with
  | arrival w x=>simp [isMark,h]
  | boundary w=>cases w <;> simp [isMark,h,eq_comm]

private theorem mark_take (g : Fin k) (before : List (PhysicalEvent n k cap b)) (mark : PhysicalEvent n k cap b) (rest)
    (prior : ∀e∈before,isMark g e=false) (go : isMark g mark=true) :
    (before++mark::rest).takeWhile (fun e=>!(isMark g e))=before:=by
  induction before with
  | nil=>simp [go]
  | cons e xs ih=>
    simp only [List.cons_append,List.takeWhile_cons,prior e List.mem_cons_self, Bool.not_false, ↓reduceIte, List.cons.injEq,true_and]
    exact ih (fun u hu=>prior u (List.mem_cons_of_mem e hu))

theorem GroupVisit.elapsed (G : GraphInput n) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m) (pre late : List (Window k×Request))
    (g : Fin k) (q : ℚ) (den : ℕ→ℕ) (N : ℕ) (z : Master n k cap b m D)
    (v : GroupVisit G c colors guard id pre late g q den N z) (early : .mark g∉pre.map Prod.fst) :
    edgeSet ((beforeMark g ⟨[],[],z.2⟩).flatMap eventRows).toFinset=edgeSet (G.records \ v.start.2):=by
  obtain ⟨old⟩:=requests_interval G c guard id z.1 pre (v.initial,G.records) v.start v.previous
  obtain ⟨part⟩:=requests_interval G c guard id z.1 _ v.start v.installed
    (v.following G c colors guard id pre late g q den N z).1
  have head:=part.firstOp
  obtain ⟨rest,eof⟩:=(journal_eof G c guard id z.1 late v.installed z v.finish).2
  have initial:=initial_log colors guard v.initial v.init
  have hist : v.start.1.reverseEvents.reverse=old.events:=by simpa [initial] using old.journal
  have inputs : (old.events.flatMap eventRows).toFinset⊆G.records:=by
    obtain ⟨p,hp,_,path⟩:=calendar_prefix_witness c guard id z.1 pre (v.initial,G.records) v.start v.previous
    obtain ⟨actual⟩:=execution_slice c guard id z.1 p.1 v.initial v.start.1 path
    have eq : old.events=actual.rows:=by rw [←hist,actual.journal,initial];simp
    rw [eq,slice_records _ _ _ actual]
    have ord : p.2.toList∈orders p.2:=mem_orders.mpr (List.Perm.refl _)
    have all:=full_offer_order id pre G.records p hp p.2.toList ord
    have mono (a b : List (Op (Window k) (Record n))) : offeredRows a<+:offeredRows (a++b):=by
      induction a with
      | nil=>simp [offeredRows]
      | cons q a ih=>cases q <;> simp_all [offeredRows]
    intro x present
    apply (order_set all) ▸ List.mem_toFinset.mpr
    exact (mono p.1 (p.2.toList.map (Op.arrival none))).subset (List.mem_toFinset.mp present)
  have miss : ∀e∈old.events,isMark g e=false:=by
    intro event found
    by_contra bad
    have kind:=(mark_iff g event).mp (by simpa using bad)
    apply early;rw [←old.boundaries]
    exact List.mem_filterMap.mpr ⟨event,found,by rw [kind];rfl⟩
  cases parts : part.events with
  | nil=>rw [parts] at head;contradiction
  | cons mark next=>
    rw [parts] at head
    have yes : isMark g mark=true:=(mark_iff _ _).mpr (Option.some.inj head)
    change edgeSet (((z.2.reverseEvents.reverse.takeWhile _).flatMap eventRows).toFinset)=_
    rw [eof,part.journal,hist,parts,List.append_assoc,List.cons_append,mark_take g old.events mark _ miss yes]
    rw [←old.unseen]
    exact congrArg edgeSet (Finset.sdiff_sdiff_eq_self inputs).symm

end MatchingPTAS.CausalCall
