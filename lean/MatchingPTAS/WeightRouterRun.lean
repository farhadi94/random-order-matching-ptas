import MatchingPTAS.WeightRouterMachine
import MatchingPTAS.WeightRouterLookup

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset UnknownLength
variable {n b : ℕ}

structure RouterState (b : ℕ) where
  high : ℚ
  keys : List (Key b)
  gates : ℕ

def observe (s : RouterState b) (x : Record n) : RouterState b :=
  let z:=serialUpdate b s.keys s.high x
  ⟨z.result.maximum,z.result.keys,s.gates+z.gates⟩

def routeInput (b : ℕ) (q : List (Record n)) := q.foldl observe (⟨0,[],0⟩ : RouterState b)

theorem unknown_range_trace (hb : 1<b) (hn : 0<n) (B : ℕ) (q : List (Record n)) (fit : ∀y∈q,recordBound B y) :
    let T:=b*(b+Nat.log b n+1)
    let K:=updateGates b (B+1) (indexBits n) T (B+2*b+2) (B+b)
    let r:=routeInput b q
    let l:=shape (rules n b) q
    r.high=l.maximum ∧ r.keys.toFinset=l.keys ∧ r.keys.Nodup ∧ r.gates≤q.length*K := by
  intro T K
  induction q using List.reverseRecOn with
  | nil=>simp [routeInput,shape]
  | append_singleton q x ih=>
    let h:=routeInput b q
    let l:=shape (rules n b) q
    let z:=serialUpdate b h.keys h.high x
    have past : ∀y∈q,recordBound B y:=fun y hy=>fit y (List.mem_append_left _ hy)
    have last:=fit x (by simp)
    obtain ⟨hi,keys,unique,used⟩:=ih past
    change h.high=l.maximum at hi
    change h.keys.toFinset=l.keys at keys
    have state : (⟨h.high,h.keys.toFinset⟩ : Layout (Key b))=l:=by rw [hi,keys]
    have check:=update_spec hb h.keys unique h.high (hi ▸ max_nonneg q) x
    have cost : z.gates≤K:=by
      change (serialUpdate b h.keys h.high x).gates≤_
      rw [hi];exact router_step_work hb hn B q past x last h.keys unique keys
    rw [state] at check
    have actual : routeInput b (q++[x])=observe h x:=by simp [routeInput,h,List.foldl_append]
    rw [actual,shape_append]
    refine ⟨check.1,check.2.1,check.2.2.1,?_⟩
    change h.gates+z.gates≤_
    simpa [Nat.add_mul] using Nat.add_le_add used cost

/-- A common upper envelope for the linear table searches needed to
dispatch old child-state handles and newly rounded labels at one update. -/
theorem dispatch_work (hb : 1<b) (hn : 0<n) (B : ℕ) (q : List (Record n))
    (fit : ∀y∈q,recordBound B y) (x : Record n) (fitX : recordBound B x)
    (old : List (Key b×A)) (order:(old.map Prod.fst).toFinset=(shape (rules n b) q).keys)
    (unique:(old.map Prod.fst).Nodup) :
    let l:=shape (rules n b) q
    let d:=(serialUpdate b (old.map Prod.fst) l.maximum x).result
    let T:=b*(b+Nat.log b n+1)
    let w:=B+2*b+2
    (appointments old d.forwarded d.keys).gates≤T*((T+b)*(3*b+3*w+5)) := by
  intro l d T w
  have oldlen : old.length≤T:=by
    rw [←List.length_map (as:=old) Prod.fst,←List.toFinset_card_of_nodup unique,order]
    exact prefix_count hn hb q
  have proper : (⟨l.maximum,(old.map Prod.fst).toFinset⟩ : Layout (Key b))=l:=by rw [order]
  have aux:=update_spec hb (old.map Prod.fst) unique l.maximum (max_nonneg q) x
  let new:=update (rules n b) l x
  rw [proper] at aux
  have member (k) (inNew:k∈d.keys) : k∈l.keys∪hits b x:=
    (mem_filter.mp (aux.2.1 ▸ List.mem_toFinset.mpr inNew)).1
  have bounded (k) (present:k∈l.keys∪hits b x):keyWidth k≤w:=
    Nat.succ_le_succ ((Nat.log_le_self _ _).trans (update_exponents hb q fit x fitX k present).2.2)
  have a:=appointments_exact old d.forwarded d.keys w
    (fun p hp=>bounded p.1 (mem_union_left _ (order ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩))))
    (fun p hp=>bounded p.1 (mem_union_right _ ((aux.2.2.2.1 p.1 p.2).mp hp).2.1))
    (fun k hk=>bounded k (member k hk))
  have nkeys : d.keys.length≤T:=by
    rw [←List.toFinset_card_of_nodup aux.2.2.1,aux.2.1,←shape_append]
    exact prefix_count hn hb (q++[x])
  exact a.2.trans (Nat.mul_le_mul nkeys (Nat.mul_le_mul_right _ (Nat.add_le_add oldlen aux.2.2.2.2)))

end MatchingPTAS.WeightBlocks
