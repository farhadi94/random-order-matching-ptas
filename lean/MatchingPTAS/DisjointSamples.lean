import MatchingPTAS.StageProjection

/-! In the initial censor interval a comparison matching may depend on all
reference marks. Candidate arrival marks remain independent because the
two edge sets are disjoint subsets of the same original stream. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset
open scoped Classical
variable {u v m : ℕ} {A : Type*} [Fintype A]

private theorem disjoint_test (μ : Fin m → PMF A) (l : Fin u ↪ Fin m) (r : Fin v ↪ Fin m)
    (sep : ∀ i j,l i≠r j) (g : Fin u → A → ℝ) (h : Fin v → A → ℝ) :
    productMean μ (fun z => (∏ i,g i (z (l i)))*(∏ j,h j (z (r j)))) =
      (∏ i,oneMean (μ (l i)) (g i))*(∏ j,oneMean (μ (r j)) (h j)) := by
  let inc : Fin (u+v) ↪ Fin m := ⟨Fin.append l r,Fin.append_injective_iff.mpr ⟨l.injective,r.injective,sep⟩⟩
  let f := Fin.append g h
  have eq := projected_test μ inc f
  simpa only [Fin.prod_univ_add,inc,Function.Embedding.coeFn_mk,f,Fin.append_left,Fin.append_right] using eq

private def atom (x : Fin u → A) (i : Fin u) (a : A) : ℝ := if a=x i then 1 else 0

private theorem atom_id (x y : Fin u → A) :
    (∏ i,atom y i (x i)) = if x=y then (1:ℝ) else 0 := by
  by_cases same : x=y
  · simp [atom,same]
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun h => same (funext h))
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [atom,hi]),if_neg same]

theorem disjoint_samples (μ : Fin m → PMF A) (l : Fin u ↪ Fin m) (r : Fin v ↪ Fin m)
    (sep : ∀ i j,l i≠r j) (f : (Fin u → A) → (Fin v → A) → ℝ) :
    productMean μ (fun z => f (fun i => z (l i)) (fun j => z (r j))) =
      productMean (fun i => μ (l i)) (fun x => productMean (fun j => μ (r j)) (f x)) := by
  let a := fun (x : Fin u → A) (y : Fin v → A) =>
    ∑ p : (Fin u → A) × (Fin v → A), f p.1 p.2*((∏ i,atom p.1 i (x i))*(∏ j,atom p.2 j (y j)))
  have expand (x : Fin u → A) (y : Fin v → A) : f x y=a x y := by
    have point (p : (Fin u → A) × (Fin v → A)) : f p.1 p.2*((∏ i,atom p.1 i (x i))*(∏ j,atom p.2 j (y j))) =
        if p=(x,y) then f x y else 0 := by
      rw [atom_id,atom_id];rcases p with ⟨p,q⟩
      by_cases h : x=p <;> by_cases h' : y=q <;> simp [h,h',eq_comm] at *
    simp [a,point]
  conv_lhs => enter [2];ext z;rw [expand]
  conv_rhs => enter [2];ext x;enter [2];change fun y => f x y;ext y;rw [expand]
  simp only [a]
  simp_rw [product_sum,product_scale,disjoint_test μ l r sep]
  simp only [product_test,← mul_assoc]
  apply Finset.sum_congr rfl
  intro p _
  let k := ∏ j,oneMean (μ (r j)) (atom p.2 j)
  have swap (x : Fin u → A) : (∏ i,atom p.1 i (x i))*k = k*(∏ i,atom p.1 i (x i)) := mul_comm _ _
  change _ = f p.1 p.2*productMean (fun i => μ (l i)) (fun x => (∏ i,atom p.1 i (x i))*k)
  simp_rw [swap,product_scale,product_test]
  dsimp [k];ring

end MatchingPTAS.Concentration
