import MatchingPTAS.PriceOptimalityIteration
import Mathlib.Tactic

/-! # Exact integer arithmetic for the projected price iteration

All input integer weights use a common fixed scale Q for step parameters.
In round t prices lie on the grid with denominator (Q²)^t, irrespective
of the number of physical vertices. -/
namespace MatchingPTAS.Resources
open Price
variable {n : ℕ}

def gridStep (B : Finset (Edge n)) (w : Edge n→ℕ) (W Q S M K V : ℕ) (y : Fin n→ℤ) (v : Fin n) : ℤ :=
  let deficits := ∑e∈incidentEdges B v,max ((w e:ℤ)*V - y v - y (otherEndpoint v e)) 0
  let z := y v*(Q:ℤ)^2 - S*((Q:ℤ)*V + M*y v - K*deficits)
  min ((W:ℤ)*(V*Q^2:ℕ)) (max z 0)

theorem gridStep_range (B : Finset (Edge n)) (w : Edge n→ℕ) (W Q S M K V : ℕ) (y : Fin n→ℤ) (v : Fin n) :
    0≤gridStep B w W Q S M K V y v ∧ gridStep B w W Q S M K V y v≤(W:ℤ)*(V*Q^2:ℕ) :=
  ⟨le_min (by positivity) (le_max_right ..),min_le_left ..⟩

theorem gridStep_eq (B : Finset (Edge n)) (w : Edge n→ℕ) (W Q S M K V : ℕ) (pQ : 0<Q) (pV : 0<V)
    (y : Fin n→ℤ) (v : Fin n) :
    (gridStep B w W Q S M K V y v:ℝ)/((V:ℝ)*Q^2) =
      graphUpdate B (fun e=>(w e:ℝ)) W ((S:ℝ)/Q) ((M:ℝ)/Q) ((K:ℝ)/Q) (fun u=>(y u:ℝ)/V) v := by
  let N := incidentEdges B v
  let D := ∑e∈N,max ((w e:ℤ)*V - y v - y (otherEndpoint v e)) 0
  have vp : (0:ℝ)<V := by exact_mod_cast pV
  have qp : (0:ℝ)<Q := by exact_mod_cast pQ
  have cp : (0:ℝ) < V*Q^2 := by positivity
  have obj : (D:ℝ)/V = ∑e∈N,max ((w e:ℝ)-(y v:ℝ)/V-(y (otherEndpoint v e):ℝ)/V) 0 := by
    dsimp only [D]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl;intro e _
    rw [←max_div_div_right vp.le,zero_div,sub_div,sub_div,mul_div_cancel_right₀ _ vp.ne']
  change (↑(min ((W:ℤ)*(V*Q^2:ℕ)) (max (y v*(Q:ℤ)^2 - S*((Q:ℤ)*V + M*y v - K*D)) 0)):ℝ)/_ =
    min (W:ℝ) (max ((y v:ℝ)/V-(S:ℝ)/Q*(1+(M:ℝ)/Q*((y v:ℝ)/V)-(K:ℝ)/Q* _)) 0)
  push_cast
  rw [←min_div_div_right cp.le,←max_div_div_right cp.le,zero_div,←obj]
  congr 2 <;> field_simp

def gridIter (B : Finset (Edge n)) (w : Edge n→ℕ) (W Q S M K : ℕ) : ℕ→Fin n→ℤ
  | 0 => fun _=>0
  | t+1 => gridStep B w W Q S M K ((Q^2)^t) (gridIter B w W Q S M K t)

/-- The actual fixed-grid integer algorithm is exactly the real-valued
analytical iteration at every vertex and time, including both clips. -/
theorem gridIter_eq (B : Finset (Edge n)) (w : Edge n→ℕ) (W Q S M K : ℕ) (pQ : 0<Q) (t : ℕ) :
    (fun v=>(gridIter B w W Q S M K t v:ℝ)/((Q:ℝ)^2)^t) =
      priceIterates B (fun e=>(w e:ℝ)) W ((S:ℝ)/Q) ((M:ℝ)/Q) ((K:ℝ)/Q) t := by
  induction t with
  | zero => funext v;simp [gridIter,priceIterates]
  | succ t ih =>
    funext v
    have eq := gridStep_eq B w W Q S M K ((Q^2)^t) pQ (by positivity) (gridIter B w W Q S M K t) v
    simp only [Nat.cast_pow] at eq
    simpa only [gridIter,priceIterates,pow_succ,←ih] using eq

theorem gridIter_range (B : Finset (Edge n)) (w : Edge n→ℕ) (W Q S M K t : ℕ) (v : Fin n) :
    0≤gridIter B w W Q S M K t v ∧ gridIter B w W Q S M K t v ≤ (W:ℤ)*((Q:ℤ)^2)^t := by
  cases t with
  | zero => simp [gridIter]
  | succ t =>
    rw [gridIter]
    obtain ⟨lo,hi⟩ := gridStep_range B w W Q S M K ((Q^2)^t) (gridIter B w W Q S M K t) v
    exact ⟨lo,by simpa only [Nat.cast_mul,Nat.cast_pow,pow_succ _ t] using hi⟩

end MatchingPTAS.Resources
