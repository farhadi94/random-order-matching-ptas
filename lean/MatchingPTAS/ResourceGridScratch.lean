import MatchingPTAS.ResourcePriceWork

/-! # Intermediate precision of the executable local price computation
The bounds hold before both clips, and over arbitrary already processed
subsets of the neighborhood. They depend only on the fixed recipe and
the support size. There is no ambient n or input precision term. -/
namespace MatchingPTAS.Resources
open Price

set_option maxHeartbeats 750000 in
theorem grid_work_words {n : ℕ} (B : Finset (Edge n)) (w : Edge n→ℕ)
    (W Q S M K t D : ℕ) (bounded : ∀e∈B,w e≤W) (size : B.card≤D) (v : Fin n)
    (done : Finset (Edge n)) (sub : done⊆incidentEdges B v) :
    let V : ℤ:=((Q:ℤ)^2)^t
    let y:=gridIter B w W Q S M K t
    let deficit:=∑e∈done,max ((w e:ℤ)*V-y v-y (otherEndpoint v e)) 0
    let z:=y v*(Q:ℤ)^2-S*((Q:ℤ)*V+M*y v-K*deficit)
    0≤deficit ∧ deficit≤(D:ℤ)*W*V ∧
    |z|≤(W:ℤ)*V*Q^2+S*((Q:ℤ)*V+M*(W*V)+K*((D:ℤ)*W*V)) := by
  intro V y deficit z
  have absdiff (a b : ℤ) : |a-b|≤|a|+|b|:=by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le a (0:ℤ) b
  have V0 : 0≤V:=by dsimp [V];positivity
  have yr (u : Fin n) : 0≤y u ∧ y u≤(W:ℤ)*V:=gridIter_range B w W Q S M K t u
  have area : done.card≤D := (Finset.card_le_card (sub.trans (Finset.filter_subset ..))).trans size
  have d0 : 0≤deficit:=Finset.sum_nonneg (fun _ _=>le_max_right ..)
  have d1 : deficit≤(D:ℤ)*W*V := by
    calc
      _≤∑ _e∈done,(W:ℤ)*V:=by
        apply Finset.sum_le_sum;intro e he
        have win :=bounded e ((Finset.filter_subset ..) (sub he))
        have ww : (w e:ℤ)≤W:=by exact_mod_cast win
        exact max_le (by linarith only [mul_le_mul_of_nonneg_right ww V0,(yr v).1,(yr (otherEndpoint v e)).1]) (by positivity)
      _=(done.card:ℤ)*(W*V):=by simp
      _≤(D:ℤ)*W*V:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_right (by exact_mod_cast area) (by positivity)
  refine ⟨d0,d1,?_⟩
  have yy:=yr v
  have num : |y v*(Q:ℤ)^2|≤(W:ℤ)*V*Q^2:=by
    rw [abs_of_nonneg (mul_nonneg yy.1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right yy.2 (sq_nonneg _)
  have deriv : |(Q:ℤ)*V+M*y v-K*deficit|≤(Q:ℤ)*V+M*(W*V)+K*(D*W*V):=by
    apply (absdiff _ _).trans
    rw [abs_of_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) yy.1)),abs_of_nonneg (mul_nonneg (by positivity) d0)]
    exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left yy.2 (by positivity)) _) (mul_le_mul_of_nonneg_left d1 (by positivity))
  exact (absdiff _ _).trans (add_le_add num (by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg S)];exact mul_le_mul_of_nonneg_left deriv (by positivity)))

end MatchingPTAS.Resources
