import MatchingPTAS.ResourceEstimator

/-! # Causal accumulation of the second-interval candidate-neighbor estimates -/
namespace MatchingPTAS.Resources
open LocalPatterns
variable {n : ℕ}

def neighborTerm {α : Type*} [Zero α] (score : Fin n→α) (e : Edge n) (v : Fin n) :=
  if v=e.lo then score e.hi else if v=e.hi then score e.lo else 0

/-- For each physical arrival touch exactly its two endpoint counters. -/
def offerNeighbor (score load : Fin n→ℤ) (e : Edge n) : Fin n→ℤ :=
  Function.update (Function.update load e.lo (load e.lo + score e.hi)) e.hi (load e.hi + score e.lo)

theorem offerNeighbor_eq (score load : Fin n→ℤ) (e : Edge n) (v : Fin n) :
    offerNeighbor score load e v = load v + neighborTerm score e v := by
  have he := Fin.ne_of_lt e.lt
  by_cases hl : v=e.lo
  · subst v; simp [offerNeighbor,neighborTerm,he]
  · by_cases hh : v=e.hi
    · subst v;simp [offerNeighbor,neighborTerm,he.symm]
    · simp [offerNeighbor,neighborTerm,hl,hh]

/-- The row array is prospective: only the current candidate is needed. -/
def scanNeighbors (score : Fin n→ℤ) (js : List (Edge n)) := js.foldl (offerNeighbor score) (fun _=>0)

private theorem fold_rows (score load : Fin n→ℤ) (js : List (Edge n)) (v : Fin n) :
    (js.foldl (offerNeighbor score) load) v = load v + (js.map (fun e=>neighborTerm score e v)).sum := by
  induction js generalizing load with
  | nil => simp
  | cons e es ih => simp [ih,offerNeighbor_eq,add_assoc]

theorem scanNeighbors_eq (score : Fin n→ℤ) (js : List (Edge n)) (v : Fin n) :
    scanNeighbors score js v = (js.map (fun e=>neighborTerm score e v)).sum := by
  simpa [scanNeighbors] using fold_rows score (fun _=>0) js v

theorem scanNeighbors_bound (score : Fin n→ℤ) (U : ℤ) (pos : 0≤U) (size : ∀u,|score u|≤U)
    (js : List (Edge n)) (v : Fin n) : |scanNeighbors score js v|≤(js.length:ℤ)*U := by
  rw [scanNeighbors_eq]
  induction js with
  | nil => simp
  | cons e es ih =>
    have ht : |neighborTerm score e v|≤U := by
      unfold neighborTerm; split <;> try exact size _
      split;exact size _;simpa using pos
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le ..).trans ((add_le_add ht ih).trans_eq (by ring))

private theorem dividedRow (nums : Fin n→ℤ) (C : ℚ) (js : List (Edge n)) (v : Fin n) :
    (scanNeighbors nums js v : ℚ)/C =
      (js.map (fun e=>neighborTerm (fun u=>(nums u:ℚ)/C) e v)).sum := by
  rw [scanNeighbors_eq]
  induction js with
  | nil => simp
  | cons e es ih =>
    have one : ((neighborTerm nums e v : ℤ) : ℚ)/C = neighborTerm (fun u=>(nums u:ℚ)/C) e v := by
      unfold neighborTerm;split <;> try rfl
      split;rfl;simp
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div,ih,one]

/-- Both steps of the estimate occur on physical arrays: compute root scores
from the first-interval rows; process each subsequent candidate once.
Results use a common denominator and an explicit row-wise numerator bound. -/
theorem physical_neighbor_counter (P : Polynomial ℚ) (K : ℕ) :
    ∃D C A : ℕ,0<C ∧ ∀ {n m : ℕ} (label : Fin m→Edge n) (_inj : Function.Injective label)
      (f : Fin n→Finset (Edge n)→ℚ) (_boolean : ∀v Q,f v Q=0 ∨ f v Q=1)
      {a d:ℕ},0<a → 0<d → a≤d → ∀ (js : List (Edge n)) (v : Fin n),
      let co (u : Fin n) := coeff (fun S => rawScore P (f u) K S ^ 2)
      let nums (u : Fin n) := stageCounter label (co u) D C a d
      let rootScore (u : Fin n) := ∑Q∈(Finset.univ.image label).powerset,(co u Q)/(((a:ℚ)/d)^Q.card)
      (((scanNeighbors nums js v : ℚ)/((C:ℚ)*(a:ℚ)^D))/((a:ℚ)/d) =
        (js.map (fun e=>neighborTerm rootScore e v)).sum / ((a:ℚ)/d)) ∧
      |scanNeighbors nums js v|≤(js.length:ℤ)*((D+1:ℕ)*((m+1:ℤ)^D*((A:ℤ)*(d:ℤ)^D))) := by
  obtain ⟨D,C,A,pC,cert⟩ := squared_stage_counter P K
  refine ⟨D,C,A,pC,?_⟩
  intro n m label inj f bool a d pa pd ad js v
  let co (u : Fin n) := coeff (fun S=>rawScore P (f u) K S^2)
  let nums (u : Fin n) := stageCounter label (co u) D C a d
  have ht (u) := cert label inj (f u) (bool u) pa pd ad
  refine ⟨?_,scanNeighbors_bound nums _ (by positivity) (fun u=>(ht u).2) js v⟩
  change ((scanNeighbors nums js v:ℚ)/_)/_ = _
  rw [dividedRow]
  have heq : (fun u => (nums u:ℚ)/((C:ℚ)*(a:ℚ)^D)) =
      fun u=> ∑Q∈(Finset.univ.image label).powerset,(co u Q)/(((a:ℚ)/d)^Q.card) := funext fun u => (ht u).1
  rw [heq]

end MatchingPTAS.Resources
