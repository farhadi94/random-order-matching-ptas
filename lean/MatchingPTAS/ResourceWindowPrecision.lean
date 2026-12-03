import MatchingPTAS.ResourceCumulative

/-! # A bounded-denominator witness for every partial dense processing stage -/
namespace MatchingPTAS.Resources
variable {n : ℕ}

private theorem scale_scan (score : Fin n→ℤ) (x : ℤ) (js : List (Edge n)) (v : Fin n) :
    scanNeighbors (fun i=>score i*x) js v=scanNeighbors score js v*x := by
  simp only [scanNeighbors_eq]
  induction js with
  | nil=>simp
  | cons e js ih=>
    simp only [List.map_cons,List.sum_cons,add_mul,←ih]
    congr 1
    unfold neighborTerm
    split <;> try rfl
    split <;> simp

/-- A root score is given by its table numerator using a common C and
reference probability a/d. Each candidate occurrence is multiplied by
(u/v)/(a/d), even at a root of exceptional raw degree. For every physical
prefix of the candidate window all its updates consume one bounded
fraction, which may be added to the preceding frozen value. -/
theorem physical_window_width (T : Finset (Fin n)) (num : Fin n→ℤ) (js : List (Edge n))
    (init : Vector ℚ n) (i : Fin n) {C a d D u v A c L m : ℕ}
    (pC : 0<C) (pa : 0<a) (pd : 0<d) (pv : 0<v)
    (size : ∀j,|num j|≤(D+1:ℕ)*((m+1:ℤ)^D*((A:ℤ)*(d:ℤ)^D)))
    (hJ : js.length≤2^L) (hm : m+1≤2^L) (hd : d≤2^L) (ha : a≤d) (hu : u≤2^L) (hv : v≤2^L)
    (hD : D+1≤2^c) (hA : A≤2^c) (hC : C≤2^c) :
    let ws := fun j=>(((num j:ℚ)/((C:ℚ)*(a:ℚ)^D))/((a:ℚ)/d))*((u:ℚ)/v)
    ∃z : SignedFraction, (js.foldl (updateQ T ws) init)[i.val]=init[i.val]+z.val ∧
      |z.num|≤(2:ℤ)^(2*c+(2*D+3)*L) ∧ z.den≤2^(2*c+(2*D+3)*L) := by
  let keep := js.filter (fun e=>decide (e.lo∈T ∧ e.hi∈T))
  let N := scanNeighbors num keep i
  let z:=normalized N C a d D u v pC pa pv
  refine ⟨z,?_,?_⟩
  · have eq (j : Fin n) :
        (((num j:ℚ)/((C:ℚ)*(a:ℚ)^D))/((a:ℚ)/d))*((u:ℚ)/v) =
        ((num j*(d:ℤ)*(u:ℤ):ℤ):ℚ)/((C*a^(D+1)*v:ℕ):ℚ) :=
      (normalized_val _ _ _ _ _ _ _ pC pa pd pv).symm
    rw [show (fun j=>(((num j:ℚ)/((C:ℚ)*(a:ℚ)^D))/((a:ℚ)/d))*((u:ℚ)/v))=_ from funext eq]
    rw [window_balance,scale_scan,scale_scan]
    rfl
  · have lim := scanNeighbors_bound num _ (by positivity) size keep i
    exact normalized_bits N pC pa pv lim ((List.length_filter_le _ _).trans hJ) hm hd ha hu hv hD hA hC

end MatchingPTAS.Resources
