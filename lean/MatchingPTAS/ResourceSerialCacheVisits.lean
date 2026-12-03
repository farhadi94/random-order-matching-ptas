import MatchingPTAS.ResourceSerialCache

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

/-- The two copies of rawScore in the square each visit all Boolean leaves
of each inner Mobius term. Each visit is charged even if the same subgraph
appears elsewhere in the formula. -/
def innerVisits {n} (K : ℕ) (S : Finset (Edge n)) :=
  ((supports S).filter (fun q=>decide (q.card≤K))).flatMap supports

def coefficientVisits {n} (K : ℕ) (S : Finset (Edge n)) :=
  (supports S).flatMap (fun q=>innerVisits K q++innerVisits K q)

theorem sums_le {A} (l : List A) (cost : A→ℕ) (H : ℕ) (h:∀a∈l,cost a≤H) :
    (l.map cost).sum≤l.length*H:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have first:=h _ List.mem_cons_self
    have tail:=ih (fun x hx=>h _ (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length];omega

theorem visits_size {n} (K D : ℕ) (S : Finset (Edge n)) (hs:S.card≤D) :
    (coefficientVisits K S).length≤2*(2^D)^3 ∧ ∀q∈coefficientVisits K S,q⊆S:=by
  have bound (A : Finset (Edge n)) (sz:A.card≤D) :
      (innerVisits K A).length≤(2^D)^2 ∧ ∀q∈innerVisits K A,q⊆A:=by
    let l:=(supports A).filter (fun q=>decide (q.card≤K))
    have le:l.length≤2^D:=((List.filter_sublist ..).length_le.trans_eq (support_length A)).trans (Nat.pow_le_pow_right (by decide) sz)
    have sub (q) (h:q∈l):q⊆A:=(support_member ..).mp (List.mem_filter.mp h).1
    constructor
    · rw [innerVisits,List.length_flatMap]
      apply le_trans (sums_le l _ (2^D) (fun q h=>by rw [support_length];exact Nat.pow_le_pow_right (by decide) ((Finset.card_le_card (sub q h)).trans sz)))
        ((Nat.mul_le_mul_right _ le).trans_eq (by ring))
    · intro q h;obtain ⟨T,hs,ht⟩:=List.mem_flatMap.mp h;exact ((support_member ..).mp ht).trans (sub T hs)
  constructor
  · unfold coefficientVisits;rw [List.length_flatMap]
    have l:=(support_length S).le.trans (Nat.pow_le_pow_right (by decide) hs)
    apply le_trans (sums_le (supports S) _ (2*(2^D)^2) (fun q h=>by
      rw [List.length_append];have m:=(bound q ((Finset.card_le_card ((support_member ..).mp h)).trans hs)).1;omega))
      ((Nat.mul_le_mul_right _ l).trans_eq (by ring))
  · intro q h
    obtain ⟨a,ha,hq⟩:=List.mem_flatMap.mp h
    have sub: a⊆S:=(support_member ..).mp ha
    have valid: q∈innerVisits K a := by simpa using hq
    exact ((bound a ((Finset.card_le_card sub).trans hs)).2 q valid).trans sub

def paidTermForm {n v} (ids:n≤2^v) (S : Finset (Edge n)) (K : ℕ) (pol:ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) :=
  let table:=queryTable test (supports S)
  let read:=fun q=>cacheRead ids q table 0
  (termRows pol (fun q=>(read q).result) K S,((coefficientVisits K S).map (fun q=>(read q).gates)).sum)

theorem paid_term_form {n v} (ids:n≤2^v) (S : Finset (Edge n)) (K D : ℕ) (pol:ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (sz:S.card≤D) :
    let q:=paidTermForm ids S K pol test
    q.1=termRows pol (recalled (queryTable test (supports S))) K S ∧
    q.2≤(2*(2^D)^3)*(2^D*(2*(D*(D*(6*v)))+1)) := by
  let table:=queryTable test (supports S)
  have data (a) (h:a∈table) : a.1.card≤D:=by
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp h
    exact (Finset.card_le_card ((support_member ..).mp hs)).trans sz
  have small: table.length≤2^D:=by simp only [table,queryTable,List.length_map,support_length];exact Nat.pow_le_pow_right (by decide) sz
  have eq (s : Finset (Edge n)) : (cacheRead ids s table 0).result=recalled table s:=
    (cache_read ids s table (s.card+D) 0 (by omega) (fun a h=>by have:=data a h;omega)).1
  obtain ⟨length,each⟩:=visits_size K D S sz
  constructor
  · change termRows pol _ K S=_;rw [funext eq]
  · change ((coefficientVisits K S).map _).sum≤_
    apply (sums_le _ _ _ (fun a h=>?_)).trans (Nat.mul_le_mul_right _ length)
    obtain ⟨_,c⟩:=cache_read ids a table D 0 ((Finset.card_le_card (each a h)).trans sz) data
    rw [Nat.zero_add] at c
    exact c.trans (Nat.mul_le_mul_right _ small)

end MatchingPTAS.Resources.Serial
