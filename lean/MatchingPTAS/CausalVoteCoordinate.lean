import MatchingPTAS.CausalCallVotes
import MatchingPTAS.CausalStaticTickets

/-! Reading one slot of a physical record's final vote vector requires
its own independent ticket and the completed votes in earlier slots. -/
namespace MatchingPTAS.CausalCall
open Resources
variable {n k : ℕ}

private theorem component_step (permit : Fin k→Vector Bool k→Record n→Bool) (rules : Vector (Option (Departure n)) k)
    (x : Record n) (j i : Fin k) (s : Vector Bool k) (yes : Bool) :
    (ticketStep permit rules x j s yes)[i.val]=
      if i=j ∧ (rules[j.val]).isSome ∧ permit j s x then yes else s[i.val] := by
  by_cases eq : i=j
  · subst i;simp [ticketStep];split <;> simp_all
  · have ne : j.val≠i.val := fun h=>eq (Fin.ext h.symm)
    simp [ticketStep,eq];split <;> simp_all

private theorem unchanged (permit : Fin k→Vector Bool k→Record n→Bool) (pol : Vector (Option (Departure n)) k)
    (x : Record n) (t : Fin k→Bool) (i : Fin k) (js : List (Fin k)) (absent : i∉js)
    (s : Vector Bool k) :
    (js.foldl (fun acc j=>ticketStep permit pol x j acc (t j)) s)[i.val]=s[i.val] := by
  induction js generalizing s with
  | nil=>rfl
  | cons j js ih=>
    rw [List.foldl_cons,ih (fun h=>absent (List.mem_cons_of_mem _ h)),component_step]
    simp [show i≠j from fun h=>absent (h ▸ List.mem_cons_self)]

private theorem sorted_component (permit : Fin k→Vector Bool k→Record n→Bool) (causal : readsEarlier permit)
    (pol : Vector (Option (Departure n)) k) (x : Record n) (t : Fin k→Bool)
    (js : List (Fin k)) (order : js.Pairwise (· < ·)) (i : Fin k) (inside : i∈js) (s : Vector Bool k) :
    let out:=js.foldl (fun acc j=>ticketStep permit pol x j acc (t j)) s
    out[i.val]=if pol[i.val].isSome && permit i out x then t i else s[i.val] := by
  induction js generalizing s with
  | nil=>simp at inside
  | cons j js ih=>
    obtain ⟨later,ordered⟩:=List.pairwise_cons.mp order
    let next:=ticketStep permit pol x j s (t j)
    let out:=js.foldl (fun acc h=>ticketStep permit pol x h acc (t h)) next
    change out[i.val]=if pol[i.val].isSome && permit i out x then t i else s[i.val]
    rcases List.mem_cons.mp inside with rfl | back
    · have keep (l : Fin k) (hl : l ≤ i) : out[l.val]=next[l.val] :=
        unchanged permit pol x t l js (fun m=>not_lt_of_ge hl (later l m)) next
      have old : bitAgree i.val s out := by
        intro l hl
        rw [keep l (le_of_lt hl)]
        change s[l.val]=(ticketStep permit pol x i s (t i))[l.val]
        rw [component_step]
        simp [show l≠i from ne_of_lt hl]
      rw [←causal i s out x old,keep i le_rfl]
      change (ticketStep permit pol x i s (t i))[i.val]=_
      rw [component_step]
      simp
    · have h:=ih ordered back next
      change out[i.val]=if pol[i.val].isSome && permit i out x then t i else next[i.val] at h
      rw [h]
      have ne : i≠j:=Ne.symm (ne_of_lt (later i back))
      simp [next,component_step,ne]

theorem vote_coordinate (permit : Fin k→Vector Bool k→Record n→Bool) (causal : readsEarlier permit)
    (pol : Vector (Option (Departure n)) k) (x : Record n) (t : Fin k→Bool) (j : Fin k) :
    let out:=voteBits permit pol x t
    out[j.val]=(pol[j.val].isSome && permit j out x && t j) := by
  have h:=sorted_component permit causal pol x t (List.finRange k) (List.pairwise_lt_finRange k)
    j (List.mem_finRange j) (Vector.replicate k false)
  change (voteBits permit pol x t)[j.val]=_
  change (voteBits permit pol x t)[j.val]=(if pol[j.val].isSome && permit j (voteBits permit pol x t) x then t j else (Vector.replicate k false)[j.val]) at h
  rw [h,Vector.getElem_replicate]
  cases pol[j.val].isSome <;> cases permit j (voteBits permit pol x t) x <;> simp

theorem own_ticket (D : ℕ) (permit : Fin k→Vector Bool k→Record n→Bool) (causal : readsEarlier permit)
    (pol : Vector (Option (Departure n)) k) (x : Record n) (fields : Fin k → Fin (D+2) → Bool) (j : Fin k)
    (rule : Departure n) (frozen : pol[j.val]=some rule) :
    let out:=voteBits permit pol x (fun i=>takeField D pol x i (fields i))
    out[j.val]=(permit j out x && takeField D pol x j (fields j)) := by
  intro out
  rw [show out[j.val]=_ from vote_coordinate permit causal pol x _ j]
  simp [frozen,out]

end MatchingPTAS.CausalCall
