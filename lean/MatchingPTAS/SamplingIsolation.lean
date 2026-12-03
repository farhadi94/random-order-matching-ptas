import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isolated edges in the suffix sample

Fix the training history and the unordered suffix. We use one Boolean coordinate per
physical edge, and write out the finite product distribution. All probabilities are rational.
-/

namespace MatchingPTAS.Sampling

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

def coin (p : ℚ) (b : Bool) : ℚ := if b then p else 1 - p

def mean (p : E → ℚ) (f : (E → Bool) → ℚ) : ℚ :=
  ∑ ω : E → Bool, (∏ e, coin (p e) (ω e)) * f ω

/-- A product of single-edge tests under independent sampling. -/
theorem mean_product (p : E → ℚ) (g : E → Bool → ℚ) :
    mean p (fun ω => ∏ e, g e (ω e)) = ∏ e, ∑ b : Bool, coin (p e) b * g e b := by
  simp only [mean, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem mean_one (p : E → ℚ) : mean p (fun _ => 1) = 1 := by
  simpa [coin, Fintype.sum_bool] using mean_product p (fun _ _ => 1)

/-- The edge `e` is marked and every edge in its conflict set is unmarked. -/
def isolated (e : E) (s : Finset E) (ω : E → Bool) : Prop :=
  ω e = true ∧ ∀ f ∈ s, ω f = false

instance (e : E) (s : Finset E) (ω : E → Bool) : Decidable (isolated e s ω) :=
  inferInstanceAs (Decidable (ω e = true ∧ ∀ f ∈ s, ω f = false))

/-- The exact probability of isolation, before using any graph degree bound. -/
theorem isolation_probability (p : E → ℚ) (e : E) (s : Finset E) (he : e ∉ s) :
    mean p (fun ω => if isolated e s ω then 1 else 0) = p e * ∏ f ∈ s, (1-p f) := by
  classical
  let accepts (f : E) (b : Bool) : Prop := if f = e then b = true else f ∈ s → b = false
  have htest (ω : E → Bool) : isolated e s ω ↔ ∀ f, accepts f (ω f) := by
    constructor
    · rintro ⟨hq, hs⟩ f
      by_cases hf : f = e
      · simp [accepts, hf, hq]
      · simpa [accepts, hf] using hs f
    · intro h
      refine ⟨by simpa [accepts] using h e, ?_⟩
      intro f hf
      have hne : f ≠ e := fun hfe => he (hfe ▸ hf)
      simpa [accepts, hne, hf] using h f
  have hprob (f : E) : (∑ b : Bool, coin (p f) b * (if accepts f b then 1 else 0)) =
      if f = e then p e else if f ∈ s then 1 - p f else 1 := by
    by_cases h : f = e <;> by_cases hf : f ∈ s <;> simp [accepts, h, hf, coin]
  calc
    _ = mean p (fun ω => ∏ f, if accepts f (ω f) then 1 else 0) := by
      congr 1; funext ω; rw [if_congr (htest ω) rfl rfl]
      exact (Fintype.prod_boole (M₀ := ℚ) (p := fun f => accepts f (ω f))).symm
    _ = ∏ f, (if f = e then p e else if f ∈ s then 1 - p f else 1) := by
      rw [mean_product p (fun f b => if accepts f b then 1 else 0)]; exact Finset.prod_congr rfl (fun f _ => hprob f)
    _ = p e * ∏ f ∈ s, (1 - p f) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]; congr 1
      · simp
      · calc
          _ = ∏ f ∈ (Finset.univ.erase e), (if f ∈ s then 1-p f else 1) := by
            apply Finset.prod_congr rfl; intro f hf; simp [Finset.ne_of_mem_erase hf]
          _ = _ := by
            rw [← Finset.prod_filter]; congr 1; ext f; simp; grind

omit [Fintype E] in
/-- The union bound for independent no-mark probabilities. -/
theorem one_sub_sum_le_prod (s : Finset E) (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) :
    1 - ∑ f ∈ s, p f ≤ ∏ f ∈ s, (1 - p f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert f s hf ih =>
    rw [Finset.sum_insert hf, Finset.prod_insert hf]
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp f).2)
    have hsum := Finset.sum_nonneg (s := s) (fun j _ => (hp j).1)
    nlinarith [mul_nonneg (hp f).1 hsum]

/-- If the total marking probability of the competitors is at most one half,
`e` contributes at least half its marking probability to the expected matching size. -/
theorem isolation_lower (p : E → ℚ) (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1)
    (e : E) (s : Finset E) (he : e ∉ s) (hs : ∑ f ∈ s, p f ≤ 1/2) :
    p e / 2 ≤ mean p (fun ω => if isolated e s ω then 1 else 0) := by
  rw [isolation_probability p e s he]
  have h := mul_le_mul_of_nonneg_left (one_sub_sum_le_prod s p hp) (hp e).1
  have hh : (1/2 : ℚ) ≤ 1 - ∑ f ∈ s, p f := by linarith
  linarith [mul_le_mul_of_nonneg_left hh (hp e).1]

/-- Sum the isolation probabilities across the *same* global edge sample. -/
theorem expected_isolated (p : E → ℚ) (s : E → Finset E)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (he : ∀ e, e ∉ s e)
    (hs : ∀ e, ∑ f ∈ s e, p f ≤ 1/2) :
    (∑ e, p e) / 2 ≤ mean p (fun ω => ∑ e, if isolated e (s e) ω then 1 else 0) := by
  calc
    (∑ e, p e) / 2 = ∑ e, p e / 2 := by rw [Finset.sum_div]
    _ ≤ ∑ e, mean p (fun ω => if isolated e (s e) ω then 1 else 0) :=
      Finset.sum_le_sum (fun e _ => isolation_lower p hp e (s e) (he e) (hs e))
    _ = _ := by simp only [mean, Finset.mul_sum]; rw [Finset.sum_comm]

section Graph
variable {V : Type*} [DecidableEq V] (left right : E → V)

def incident (v : V) (e : E) : Prop := left e = v ∨ right e = v

instance (v : V) (e : E) : Decidable (incident left right v e) :=
  inferInstanceAs (Decidable (left e = v ∨ right e = v))

/-- Other physical edges meeting either endpoint. -/
def conflicts (e : E) : Finset E := Finset.univ.filter fun f =>
  f ≠ e ∧ (incident left right (left e) f ∨ incident left right (right e) f)

def load (x : E → ℚ) (v : V) : ℚ := ∑ f, if incident left right v f then x f else 0

theorem conflict_mass_le_loads (x : E → ℚ) (hx : ∀ e, 0 ≤ x e) (e : E) :
    ∑ f ∈ conflicts left right e, x f ≤ load left right x (left e) + load left right x (right e) := by
  classical
  unfold conflicts load
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  by_cases hf : f = e <;> by_cases hl : incident left right (left e) f <;>
    by_cases hr : incident left right (right e) f <;> simp [hf, hl, hr, hx] <;> grind

omit [DecidableEq E] in
/-- An edge's own mass is bounded by its incident vertex load. -/
theorem le_own_load (x : E → ℚ) (hx : ∀ e, 0 ≤ x e) (e : E) :
    x e ≤ load left right x (left e) := by
  have h := Finset.single_le_sum (f := fun f => if incident left right (left e) f then x f else 0)
    (s := Finset.univ) (a := e) (fun f _ => by split <;> grind) (Finset.mem_univ e)
  simpa [load, incident] using h

/-- The isolated physical edges are retained and no two share an endpoint. -/
theorem isolated_pairwise (ω : E → Bool) (e f : E) (hne : e ≠ f)
    (he : isolated e (conflicts left right e) ω) (hf : isolated f (conflicts left right f) ω) :
    ω e = true ∧ ¬(incident left right (left e) f ∨ incident left right (right e) f) := by
  refine ⟨he.1, ?_⟩
  intro h
  have hmem : f ∈ conflicts left right e := by simp [conflicts, h, Ne.symm hne]
  have ha := he.2 f hmem
  have hb := hf.1
  grind

/-- With incident mass bounded by two, independent marks of probability `x e / 8`
yield a matching of expected size at least one sixteenth of the total edge mass. -/
theorem expected_matching_from_capped_load (x : E → ℚ) (hx : ∀ f, 0 ≤ x f)
    (hload : ∀ v, load left right x v ≤ 2) :
    (∑ e, x e) / 16 ≤ mean (fun e => x e / 8)
      (fun ω => ∑ e, if isolated e (conflicts left right e) ω then 1 else 0) := by
  have hp (f : E) : 0 ≤ x f / 8 ∧ x f / 8 ≤ 1 := by
    constructor
    · linarith [hx f]
    · linarith [le_own_load left right x hx f, hload (left f)]
  have he (e : E) : e ∉ conflicts left right e := by simp [conflicts]
  have hs (e : E) : ∑ f ∈ conflicts left right e, x f / 8 ≤ 1/2 := by
    rw [← Finset.sum_div]
    linarith [conflict_mass_le_loads left right x hx e, hload (left e), hload (right e)]
  have h := expected_isolated (fun e => x e / 8) (conflicts left right) hp he hs
  rw [← Finset.sum_div] at h
  linarith

/-- Arithmetic combination with the separate certain comparison matching. -/
theorem one_thirtythird (q t mass err rank : ℚ) (hm : q - err ≤ 2*mass)
    (hr : mass/16 ≤ rank) (ht : t ≤ rank) : (t+q-err)/33 ≤ rank := by linarith

end Graph
end MatchingPTAS.Sampling
