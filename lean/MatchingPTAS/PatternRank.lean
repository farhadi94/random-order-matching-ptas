import MatchingPTAS.PatternDegree

/-! Functions of a graph represented by polynomials of bounded degree in its
edge indicators. Representations are needed only on subsets of the chosen
ambient graph, so the degree bound is independent of the ambient graph. -/
namespace MatchingPTAS.LocalPatterns

variable {E : Type*} [DecidableEq E]

def HasRankOn (H : Finset E) (f : Finset E → ℚ) (k : ℕ) : Prop :=
  ∃ terms : List (PatternTerm E), (∀ S ⊆ H, expansionValue terms S = f S) ∧
    ∀ t ∈ terms, t.support.card ≤ k

theorem HasRankOn.mono {H : Finset E} {f : Finset E → ℚ} {k l : ℕ}
    (h : HasRankOn H f k) (hkl : k ≤ l) : HasRankOn H f l := by
  obtain ⟨ts,ht,hr⟩ := h
  exact ⟨ts,ht,fun t h => (hr t h).trans hkl⟩

theorem HasRankOn.const (H : Finset E) (c : ℚ) : HasRankOn H (fun _ => c) 0 := by
  exact ⟨constTerms c,fun S _ => eval_constTerms _ _, by simp [constTerms]⟩

theorem HasRankOn.mul {H : Finset E} {f g : Finset E → ℚ} {k l : ℕ}
    (hf : HasRankOn H f k) (hg : HasRankOn H g l) :
    HasRankOn H (fun S => f S*g S) (k+l) := by
  obtain ⟨p,hp,hpr⟩ := hf
  obtain ⟨q,hq,hqr⟩ := hg
  exact ⟨expandProduct p q,fun S h => by rw [expansion_product,hp _ h,hq _ h],
    product_rank hpr hqr⟩

theorem HasRankOn.add {H : Finset E} {f g : Finset E → ℚ} {k : ℕ}
    (hf : HasRankOn H f k) (hg : HasRankOn H g k) :
    HasRankOn H (fun S => f S+g S) k := by
  obtain ⟨p,hp,hpr⟩ := hf
  obtain ⟨q,hq,hqr⟩ := hg
  exact ⟨p++q,fun S h => by rw [eval_append,hp _ h,hq _ h],
    fun t ht => (List.mem_append.mp ht).elim (hpr t) (hqr t)⟩

theorem HasRankOn.sum {ι : Type*} {H : Finset E} (A : Finset ι)
    (f : ι → Finset E → ℚ) (k : ℕ) (h : ∀ i ∈ A, HasRankOn H (f i) k) :
    HasRankOn H (fun S => ∑ i ∈ A, f i S) k := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (HasRankOn.const H 0).mono (Nat.zero_le k)
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem HasRankOn.prod {ι : Type*} {H : Finset E} (A : Finset ι)
    (f : ι → Finset E → ℚ) (k : ℕ) (h : ∀ i ∈ A, HasRankOn H (f i) k) :
    HasRankOn H (fun S => ∏ i ∈ A, f i S) (A.card*k) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using HasRankOn.const H 1
  | @insert i A hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm (A.card*k)]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem HasRankOn.term (H : Finset E) (Q : Finset E) (c : ℚ) :
    HasRankOn H (fun S => c*monomial Q S) Q.card := by
  exact ⟨[⟨Q,c⟩],fun _ _ => by simp [expansionValue,PatternTerm.eval], by simp⟩

private theorem coeff_cons (p : PatternTerm E) (ts : List (PatternTerm E)) (Q : Finset E) :
    coeff (expansionValue (p::ts)) Q =
      p.coefficient*coeff (monomial p.support) Q + coeff (expansionValue ts) Q := by
  unfold coeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  change _ * (p.coefficient*monomial p.support T+expansionValue ts T) = _
  ring

/-- Any coefficient above the rank vanishes identically. This also holds if
several terms have the same physical support. -/
theorem HasRankOn.coeff_zero {H Q : Finset E} {f : Finset E → ℚ} {k : ℕ}
    (h : HasRankOn H f k) (hq : Q ⊆ H) (hk : k < Q.card) : coeff f Q = 0 := by
  obtain ⟨ts,heval,hr⟩ := h
  have eqv : coeff f Q = coeff (expansionValue ts) Q := Finset.sum_congr rfl
    (fun T ht => by rw [heval T ((Finset.mem_powerset.mp ht).trans hq)])
  rw [eqv]
  clear eqv heval
  induction ts with
  | nil => simp [coeff,expansionValue]
  | cons t ts ih =>
    have small := hr t (List.mem_cons_self ..)
    have hn : t.support ≠ Q := fun eq => (Nat.not_le_of_lt hk) (eq ▸ small)
    rw [coeff_cons,coeff_monomial,if_neg hn,ih (fun t ht => hr t (List.mem_cons_of_mem _ ht))]
    simp

end MatchingPTAS.LocalPatterns
