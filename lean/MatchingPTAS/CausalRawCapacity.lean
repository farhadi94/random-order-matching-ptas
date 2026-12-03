import MatchingPTAS.CausalAcceptedSuffix
import MatchingPTAS.SamplingVisibleRule

/-! A small prospective suffix selected at a freeze pays for every
physical offer to that slot at every later prefix. This applies before
a possible future stop or any other slot's capacity failure. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition UnknownLength
open scoped Classical
variable {n k cap b m : ℕ}

theorem offered_count (xs : List (Record n)) (keep : Record n→Bool) (S : Finset (Edge n))
    (fresh : (xs.map Record.edge).Nodup) (belongs : ∀x∈xs,keep x=true→x.edge∈S) :
    (xs.filter keep).length≤S.card := by
  let ys:=xs.filter keep
  have sub : ys.Sublist xs:=List.filter_sublist
  have distinct : (ys.map Record.edge).Nodup:=(sub.map Record.edge).nodup fresh
  have subset : (ys.map Record.edge).toFinset⊆S:=by
    intro e h
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
    have info:=List.mem_filter.mp hx
    exact belongs x info.1 info.2
  have le:=card_le_card subset
  simpa only [List.toFinset_card_of_nodup distinct,List.length_map] using le

theorem raw_prefix_count (c : CopyCode n k cap b) (D : ℕ) (id : Edge n↪Fin m) (t : Fin m→EdgeTicket k D)
    (s : Frame n k cap b) (j : Fin k) (f : Departure n) (pol : s.policies[j.val]=some f)
    (causal : readsEarlier (c.candidate s.colors)) (xs : List (Record n)) (fresh : (xs.map Record.edge).Nodup)
    (input : Input n) (hash : Edge n→Bool) (correct : ∀e,t (id e) j (indexRule D f e)=hash e)
    (admitted : ∀x∈xs,frozenGate c s D id t j x=true → x.edge∈input.suffix) :
    (xs.filter (fun x=>(promisedVotes c s D id t x)[j.val])).length≤(rawSelected input hash).card := by
  apply offered_count _ _ _ fresh
  intro x hx hit
  have eq:=own_ticket D (c.candidate s.colors) causal s.policies x (t (id x.edge)) j f pol
  change (promisedVotes c s D id t x)[j.val]=(frozenGate c s D id t j x && takeField D s.policies x j (t (id x.edge) j)) at eq
  rw [eq,Bool.and_eq_true] at hit
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr (admitted x hx hit.1),by
    simpa only [takeField,pol,correct] using hit.2⟩

theorem raw_arrival_fits (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n↪Fin m)
    (t : Fin m→EdgeTicket k D) (s u : Frame n k cap b) (h out : FullHistory n k cap b)
    (beg : h.current=some s) (atU : out.current=some u) (j : Fin k) (d : Departure n)
    (pol : s.policies[j.val]=some d) (empty : s.boxes[j.val]=Box.live [] (by simp))
    (causal : readsEarlier (c.candidate s.colors)) (ops : List (Op (Window k) (Record n)))
    (frozen : ∀op∈ops,preservesPrefix c (j.val+1) op)
    (path : out∈(fixedOps (tracedOp c guard) (ticketArrival c guard D) t (ops.map (keyOp id)) h).support)
    (x : Record n) (yes : (promisedVotes c s D id t x)[j.val]=true)
    (fresh : ((offeredRows ops++[x]).map Record.edge).Nodup)
    (input : Input n) (hash : Edge n→Bool) (correct : ∀e,t (id e) j (indexRule D d e)=hash e)
    (admitted : ∀ (r : Record n), r∈(offeredRows ops++[x]) → frozenGate c s D id t j r = true → Record.edge r ∈ input.suffix)
    (budget : (rawSelected input hash).card≤cap) : u.boxes[j.val].rows.length<cap := by
  let v:=promisedVotes c s D id t
  let all:=offeredRows ops
  let pred : Record n→Bool:=fun r=>(v r)[j.val]
  have room:=(raw_prefix_count c D id t s j d pol causal (all++[x]) fresh input hash correct admitted).trans budget
  have hit : pred x=true:=yes
  change ((all++[x]).filter pred).length≤cap at room
  simp [List.filter_append,hit] at room
  have prior : samePrefix (j.val+1) s s.boxes h:=by
    intro y hy;rw [beg] at hy;cases hy;exact ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
  have box:=((unchanged_prefix_slots c _ D (j.val+1) id t s causal ops frozen s.boxes h out prior path u atU).2 j
    (Nat.lt_succ_self _)).2
  have one:=congrFun (advance_as_bank s.boxes v all) j
  rw [frozen_box] at one
  change (advance s.boxes v all)[j.val]=(all.filter pred).foldl Box.offer s.boxes[j.val] at one
  have enough : ([] : List (Record n)).length+(all.filter pred).length≤cap:=by simpa only [List.length_nil,Nat.zero_add] using Nat.le_of_lt room
  rw [box,one,empty,Box.fullBuffer cap _ _ enough]
  simpa [Box.rows] using room

end MatchingPTAS.CausalCall
