import MatchingPTAS.ResourceEstimator

/-! # Finite rational lookup kernel for the rooted estimator

At runtime the polynomial is represented by its values at the finitely
many degrees from 0 to D. Every powerset below is of a cursor support of
size at most D. The entire sparse physical graph never enters a powerset.
-/
namespace MatchingPTAS.Resources
open LocalPatterns
variable {n : ℕ}

def localDegree (E : Finset (Edge n)) (v : Fin n) : ℕ :=
  (E.filter (fun e => e.lo=v ∨ e.hi=v)).card

theorem localDegree_eq (E : Finset (Edge n)) (v : Fin n) : localDegree E v=(incident E v).card := by
  classical
  unfold localDegree incident
  apply congrArg Finset.card
  ext e
  constructor
  · intro he
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mem,eq.elim (fun h=>.inl h.symm) (fun h=>.inr h.symm)⟩
  · intro he
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mem,eq.elim (fun h=>.inl h.symm) (fun h=>.inr h.symm)⟩

def tableScore (pol : ℕ→ℚ) (f : Finset (Edge n)→ℚ) (K : ℕ) (S : Finset (Edge n)) : ℚ :=
  ∑ Q∈S.powerset.filter (fun Q=>Q.card≤K), coeff f Q * ∏v∈coveredVertices Q,pol (localDegree S v)

def tableCoeff (pol : ℕ→ℚ) (f : Finset (Edge n)→ℚ) (K : ℕ) (S : Finset (Edge n)) : ℚ :=
  coeff (fun T=>tableScore pol f K T ^ 2) S

theorem tableCoeff_correct (P : Polynomial ℚ) (D K : ℕ) (pol : ℕ→ℚ)
    (lookup : ∀j≤D, pol j=P.eval (j:ℚ)) (f : Finset (Edge n)→ℚ) {S : Finset (Edge n)} (size : S.card≤D) :
    tableCoeff pol f K S = coeff (fun T=>rawScore P f K T ^ 2) S := by
  apply Finset.sum_congr rfl
  intro T hT
  have small := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans size
  have score : tableScore pol f K T = rawScore P f K T := by
    unfold tableScore rawScore
    apply Finset.sum_congr rfl; intro Q hQ
    apply congrArg (coeff f Q * ·)
    apply Finset.prod_congr rfl; intro v _
    calc
      _ = P.eval (localDegree T v:ℚ) := lookup _ ((Finset.card_filter_le ..).trans small)
      _ = _ := by rw [localDegree_eq]
  dsimp only
  rw [score]

theorem stageCounter_agrees {m} (label : Fin m→Edge n) (co co' : Finset (Edge n)→ℚ) (D C a d : ℕ)
    (same : ∀s : Finset (Edge n),s.card≤D → co s=co' s) :
    stageCounter label co D C a d = stageCounter label co' D C a d := by
  unfold stageCounter
  apply Finset.sum_congr rfl;intro k hk
  rw [patternScan_eq,patternScan_eq]
  apply Finset.sum_congr rfl;intro S hS
  have size := (Finset.card_image_le : (S.image label).card≤S.card)
  rw [same _ (size.trans ((Finset.mem_powersetCard.mp hS).2.le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))]

/-- Exact inverse-probability computation with a runtime table of D+1 rational
constants. This executable kernel takes no polynomial evaluation oracle. -/
theorem tableCounter_spec {m} (label : Fin m→Edge n) (P : Polynomial ℚ) (f : Finset (Edge n)→ℚ)
    (K D C a d : ℕ) (table : Vector ℚ (D+1)) (init : ∀j : Fin (D+1),table[j.val]=P.eval (j.val:ℚ)) :
    let pol := fun j => if h : j<D+1 then table[j] else 0
    stageCounter label (tableCoeff pol f K) D C a d =
      stageCounter label (coeff (fun T=>rawScore P f K T^2)) D C a d := by
  apply stageCounter_agrees;intro S hS
  apply tableCoeff_correct _ _ _ _ _ _ hS
  intro j hj;have jh : j<D+1 := by omega
  simpa [jh] using init ⟨j,jh⟩

/-- Explicit work charges for the cursor and for nested local-rule calls,
independent of the graph supplied as the underlying physical input. -/
def cursorWork (m D : ℕ) := ∑k∈Finset.range (D+1),m^k

theorem cursorWork_le (m D : ℕ) : cursorWork m D≤(D+1)*(m+1)^D := by
  unfold cursorWork
  calc
    _ ≤ ∑_k∈Finset.range (D+1),(m+1)^D := Finset.sum_le_sum fun k hk =>
      (Nat.pow_le_pow_left (Nat.le_succ m) k).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ = _ := by simp

/-- The three nested subset sums in the actual squared coefficient inspect
at most (2^D)^3 boolean values for one cursor support. Squaring reuses its
single rational argument. -/
def queryCalls (K : ℕ) (S : Finset (Edge n)) : ℕ :=
  ∑T∈S.powerset,∑Q∈T.powerset.filter (fun Q=>Q.card≤K),Q.powerset.card

theorem queryCalls_le (K D : ℕ) (S : Finset (Edge n)) (size : S.card≤D) : queryCalls K S ≤ 2^D*(2^D*2^D) := by
  have cardpow (U : Finset (Edge n)) (h : U.card≤D) : U.powerset.card≤2^D := by
    rw [Finset.card_powerset];exact Nat.pow_le_pow_right (by decide) h
  have inner (U : Finset (Edge n)) (h : U.card≤D) :
      (∑Q∈U.powerset.filter (fun Q=>Q.card≤K),Q.powerset.card) ≤ 2^D*2^D := by
    calc
      _ ≤ ∑_Q∈U.powerset.filter (fun Q=>Q.card≤K),2^D := Finset.sum_le_sum fun Q hQ =>
        cardpow Q ((Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1)).trans h)
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul];
                  exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans (cardpow U h))
  calc
    _ ≤ ∑_T∈S.powerset,2^D*2^D := Finset.sum_le_sum fun T hT =>
      inner T ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans size)
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right _ (cardpow S size)


/-- Number of local-rule calls when all n root counters are evaluated on an
m-slot stage reference array. The formula follows the actual tuple cursor:
non-increasing tuples take zero queries, and all other cursors request the
three finite subset sums for that particular support. -/
def stageCalls {n m} (label : Fin m→Edge n) (K D : ℕ) : ℕ :=
  n*∑k∈Finset.range (D+1),∑c : Fin (m^k),
    let t := (finFunctionFinEquiv.symm c : Fin k→Fin m)
    if StrictMono t then queryCalls K ((tupleSet t).image label) else 0

theorem stageCalls_le {m} (label : Fin m→Edge n) (K D : ℕ) :
    stageCalls label K D≤n*((D+1)*(m+1)^D*(2^D*(2^D*2^D))) := by
  let H := 2^D*(2^D*2^D)
  have one (k : ℕ) (lim : k≤D) (c : Fin (m^k)) :
      (let t := (finFunctionFinEquiv.symm c : Fin k→Fin m)
       if StrictMono t then queryCalls K ((tupleSet t).image label) else 0) ≤ H := by
    dsimp only;split
    · apply queryCalls_le
      exact ((Finset.card_image_le).trans (by simpa [tupleSet] using
        (Finset.card_image_le : (Finset.univ.image (finFunctionFinEquiv.symm c : Fin k→Fin m)).card≤Finset.univ.card))).trans lim
    · exact Nat.zero_le _
  unfold stageCalls
  apply Nat.mul_le_mul_left n
  calc
    _ ≤ ∑k∈Finset.range (D+1),∑_c : Fin (m^k),H := Finset.sum_le_sum fun k hk =>
        Finset.sum_le_sum (fun c _=>one k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) c)
    _ = cursorWork m D*H := by simp [cursorWork,Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right H (cursorWork_le m D)

end MatchingPTAS.Resources
