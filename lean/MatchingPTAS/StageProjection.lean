import MatchingPTAS.StageClockLaw

/-! Projection onto the current physical candidate labels. The number of
independent coordinates in the degree concentration bound is the number of
current edges even when the ambient transcript has many more coordinates. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset
variable {n m : ℕ} {A : Type*} [Fintype A]

private theorem unit_mean (μ : PMF A) : oneMean μ (fun _ => 1)=1 := by
  simp only [oneMean, mul_one]
  rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a)]
  have norm := μ.tsum_coe
  rw [tsum_fintype] at norm
  rw [norm,ENNReal.toReal_one]

theorem projected_test (μ : Fin m → PMF A) (inc : Fin n ↪ Fin m) (g : Fin n → A → ℝ) :
    productMean μ (fun z => ∏ i,g i (z (inc i))) = ∏ i,oneMean (μ (inc i)) (g i) := by
  classical
  let f (j : Fin m) (a : A) := ∏ i : Fin n, if inc i=j then g i a else 1
  have atImg (i : Fin n) : f (inc i)=g i := by
    funext a
    simp [f,inc.injective.eq_iff]
  have offImg (j : Fin m) (out : j∉univ.image inc) : f j=(fun _ => 1) := by
    funext a
    apply Finset.prod_eq_one
    intro i _
    rw [if_neg (fun hj => out (Finset.mem_image.mpr ⟨i,mem_univ _,hj⟩))]
  have fold (u : Fin m → ℝ) (v : Fin n → ℝ) (on : ∀ i,u (inc i)=v i)
      (off : ∀ j,j∉univ.image inc → u j=1) : ∏ j,u j = ∏ i,v i := by
    calc
      _ = ∏ j∈univ.image inc,u j := (Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => off j hj)).symm
      _ = _ := by rw [Finset.prod_image (fun _ _ _ _ e => inc.injective e)]; simp only [on]
  have eq (z : Fin m → A) : ∏ j,f j (z j) = ∏ i,g i (z (inc i)) :=
    fold _ _ (fun i => by rw [atImg]) (fun j out => by rw [offImg j out])
  have same : (fun (z : Fin m → A) => ∏ i,g i (z (inc i))) = (fun z => ∏ j,f j (z j)) := funext fun z => (eq z).symm
  rw [same,product_test]
  exact fold _ _ (fun i => by rw [atImg]) (fun j out => by rw [offImg j out,unit_mean])

theorem coordinate_projection (μ : Fin m → PMF A) (inc : Fin n ↪ Fin m) (f : (Fin n → A) → ℝ) :
    productMean μ (fun z => f (fun i => z (inc i))) = productMean (fun i => μ (inc i)) f := by
  classical
  let atom := fun (y : Fin n → A) i a => if a=y i then (1:ℝ) else 0
  have expand (x : Fin n → A) : f x = ∑ y,f y*∏ i,atom y i (x i) := by
    have point y : (∏ i,atom y i (x i)) = if x=y then (1:ℝ) else 0 := by
      by_cases h : x=y
      · simp [atom,h]
      · obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun hx => h (funext hx))
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [atom,hi]),if_neg h]
    simp only [point];simp
  conv_lhs => enter [2]; ext z; rw [expand]
  conv_rhs => enter [2]; change fun z => f z; ext z; rw [expand]
  simp_rw [product_sum,product_scale,projected_test,product_test]

end MatchingPTAS.Concentration
