import MatchingPTAS.ResourceSerialCursor
import MatchingPTAS.ResourceSerialCoins
import MatchingPTAS.ResourcePartialNumerator

/-! # Real bit-serial accumulator for the installed rooted score
No integer additions on unbounded native data occur inside the term scan.
The estimator's physical tuple callback is used without a positive-sign assumption. -/
namespace MatchingPTAS.Resources.Serial
open LocalPatterns

def signedWord (w : ℕ) (z : ℤ) : Bool × Word w := (decide (z<0),fromNat w z.natAbs)

theorem signedWord_value {w z} (fit : z.natAbs<2^w) : termValue (signedWord w z)=z := by
  simp only [termValue,signedWord,fromNat_val w z.natAbs fit]
  by_cases h : z<0
  · simp [h,Int.natCast_natAbs,abs_of_neg h]
  · simp [h,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]

def empty (w : ℕ) : Acc w := ⟨zero w,zero w⟩

def scanDigits {m : ℕ} (j w : ℕ) (term : Finset (Fin m)→ℤ) : WithGates (Acc w) :=
  let f:=fun code : Fin (m^j)=>
    let xs:=finFunctionFinEquiv.symm code
    if StrictMono xs then term (tupleSet xs) else 0
  cursor (fun code=>signedWord w (f code)) (m^j) le_rfl (empty w) 0

/-- Table values enter through the same degree-j physical support.
The account includes every tuple, including those that fail increasing order. -/
theorem scanDigits_spec {m j w H : ℕ} (term : Finset (Fin m)→ℤ)
    (small : ∀z : Fin (m^j),
      (if StrictMono (finFunctionFinEquiv.symm z) then term (tupleSet (finFunctionFinEquiv.symm z)) else (0:ℤ)).natAbs≤H)
    (termFit : H<2^w) (registerFit : (m^j)*H<2^w) :
    signed (scanDigits j w term).result=patternScan m j term ∧
    (scanDigits j w term).gates=(m^j)*(5*w) := by
  let f:=fun code : Fin (m^j)=>let xs:=finFunctionFinEquiv.symm code
                                if StrictMono xs then term (tupleSet xs) else 0
  let terms:=fun c=>signedWord w (f c)
  have bits (c : Fin (m^j)) : val (terms c).2≤H:=by
    change val (fromNat w (f c).natAbs)≤_
    rw [fromNat_val _ _ ((small c).trans_lt termFit)];exact small c
  have eq : termValue ∘ terms=f := by
    funext c;exact signedWord_value ((small c).trans_lt termFit)
  have bound : used (empty w)+(m^j)*H<2^w :=by simpa [used,empty] using registerFit
  obtain ⟨v,_,g⟩:=runTerms_spec terms H bits (m^j) le_rfl (empty w) bound
  obtain ⟨r,c⟩:=cursor_run terms (m^j) le_rfl (empty w) 0
  constructor
  · change signed (cursor terms (m^j) le_rfl (empty w) 0).result=_
    rw [r,v,eq];simp [signed,empty,patternScan,f]
  · change (cursor terms (m^j) le_rfl (empty w) 0).gates=_
    rw [c,g,Nat.zero_add]

/-- All signed additions in the installed integer estimator use at most
5w(D+1)(m+1)^D gates. Computing the degree-j terms and the D+1 outer
additions are separately visible in the two displayed finite sums. -/
theorem physical_cursor_all (P : Polynomial ℚ) (K C : ℕ) :
    ∃A : ℕ,∀ {n D m t w : ℕ} (pol : ℕ→ℚ) (answer : Finset (Edge n)→Bool)
      (tab : ∀j≤D,pol j=P.eval (j:ℚ)) (labels : Fin m→Edge n) (_pt : 1≤t)
      (fit : (m+1)^D*(A*t^D)<2^w),
      let co:=tableCoeff pol (fun Q=>if answer Q then 1 else 0) K
      let run:=fun j=>scanDigits j w (fun s=>numerator 1 t D j (encoded C (co (s.image labels))))
      (∑ j∈Finset.range (D+1),signed (run j).result)=stageCounter labels co D C 1 t ∧
      (∑ j∈Finset.range (D+1),(run j).gates)≤(D+1)*(m+1)^D*(5*w) := by
  classical
  obtain ⟨A,uniform⟩:=physical_partial P K C
  refine ⟨A,?_⟩
  intro n D m t w pol answer tab labels pt fit co run
  have cardfit (j : ℕ) (hj : j≤D) : m^j≤(m+1)^D:=
    (Nat.pow_le_pow_left (by omega : m≤m+1) j).trans (Nat.pow_le_pow_right (by omega) hj)
  have Hfit : A*t^D<2^w:=by
    have h : 0<(m+1)^D:=by positivity
    have hmul : A*t^D≤(m+1)^D*(A*t^D):=by simpa using Nat.mul_le_mul_right (A*t^D) h
    exact hmul.trans_lt fit
  have one (j : ℕ) (hj : j≤D) :
      signed (run j).result=patternScan m j (fun s=>numerator 1 t D j (encoded C (co (s.image labels)))) ∧
      (run j).gates=m^j*(5*w) := by
    apply scanDigits_spec (H:=A*t^D) _ _ Hfit ((Nat.mul_le_mul_right _ (cardfit j hj)).trans_lt fit)
    intro c
    have one:=(uniform pol answer tab labels hj pt {c}).1
    simpa only [Finset.sum_singleton,Finset.card_singleton,one_mul,co] using one
  constructor
  · unfold stageCounter;exact Finset.sum_congr rfl (fun j hj=>(one j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1)
  · calc
      _≤∑ _j∈Finset.range (D+1),(m+1)^D*(5*w):=by
        apply Finset.sum_le_sum;intro j hj;have h:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [(one j h).2];exact Nat.mul_le_mul_right _ (cardfit j h)
      _=_:=by simp [Nat.mul_assoc]

theorem physical_cursor {n} (P : Polynomial ℚ) (K C : ℕ) :
    ∃A : ℕ,∀ {D m t w : ℕ} (pol : ℕ→ℚ) (answer : Finset (Edge n)→Bool)
      (tab : ∀j≤D,pol j=P.eval (j:ℚ)) (labels : Fin m→Edge n) (_pt : 1≤t)
      (fit : (m+1)^D*(A*t^D)<2^w),
      let co:=tableCoeff pol (fun Q=>if answer Q then 1 else 0) K
      let run:=fun j=>scanDigits j w (fun s=>numerator 1 t D j (encoded C (co (s.image labels))))
      (∑ j∈Finset.range (D+1),signed (run j).result)=stageCounter labels co D C 1 t ∧
      (∑ j∈Finset.range (D+1),(run j).gates)≤(D+1)*(m+1)^D*(5*w) := by
  obtain ⟨A,h⟩:=physical_cursor_all P K C
  exact ⟨A,h (n:=n)⟩

end MatchingPTAS.Resources.Serial
