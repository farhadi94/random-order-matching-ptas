import MatchingPTAS.WeightModel
import MatchingPTAS.WeightRetirement

/-! Deterministic assembly of the arbitrary-weight result from the
approximation supplied by each live integer-weight block on one good offset. -/
namespace MatchingPTAS.WeightAssembly
open Finset
variable {n : ℕ}
noncomputable section

def rounded (b : ℕ) (i : ℤ) (w : Edge n → ℚ) (e : Edge n) : ℝ :=
  let a := (b:ℝ)^(i+(b:ℤ)*WeightModel.blockId b i w e+1)
  (⌊(b:ℝ)*(w e:ℝ)/a⌋₊:ℝ)*a/b

theorem rounded_bounds {b : ℕ} (hb : 1 < b) (i : ℤ) (w : Edge n → ℚ)
    (e : Edge n) (hw : 0 < w e)
    (hk : WeightClasses.kept b i (Int.log b (w e:ℝ))) :
    (1-1/(b:ℝ))*(w e:ℝ) ≤ rounded b i w e ∧ rounded b i w e ≤ (w e:ℝ) := by
  have hbR : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  let a := (b:ℝ)^(i+(b:ℤ)*WeightModel.blockId b i w e+1)
  have H := WeightClasses.real_block_range hb i (by exact_mod_cast hw : 0 < (w e:ℝ)) hk
  rw [WeightModel.rat_log_cast hb] at H
  have ha : 0 < a := zpow_pos hbR _
  exact (WeightClasses.floor_rounding hb ha H.1 H.2).2

def total (w : Edge n → ℚ) (s : Finset (Edge n)) : ℝ := ∑ e ∈ s, (w e:ℝ)

private theorem cast_weight (w : Edge n → ℚ) (s : Finset (Edge n)) :
    (weight w s : ℝ) = total w s := map_sum (Rat.castHom ℝ) w s

/-- A comparator that discards the omitted residue and all individual
weights at or below the retirement threshold. Any remaining edge is
in a live block because its block upper boundary exceeds its weight. -/
def available (b : ℕ) (i : ℤ) (M : ℝ) (w : Edge n → ℚ) (P : Finset (Edge n)) :=
  by
  classical
  exact P.filter (fun e => WeightClasses.kept b i (Int.log b (w e:ℝ)) ∧ M/((b:ℝ)*n)<(w e:ℝ))

theorem comparator_size (P : Finset (Edge n)) (hP : IsMatching P) : P.card ≤ n := by
  calc
    P.card ≤ (univ : Finset (Fin n)).card := by
      apply card_le_card_of_injOn Edge.lo (by intro e he; exact mem_univ _)
      intro e he f hf hEF
      exact hP e.lo e he f hf (Or.inl rfl) (Or.inl hEF)
    _ = n := by simp

/-- There exists a genuine omitted residue for which this live comparator
keeps at least (1-2/b) of the original matching weight. -/
theorem exists_good_available {b : ℕ} (hb : 1 < b) (hn : 0 < n)
    (w : Edge n → ℚ) (P : Finset (Edge n)) (hP : IsMatching P)
    (M : ℝ) (hm : 0 ≤ M) (hmax : M ≤ total w P) :
    ∃ i : Fin b, (1-2/(b:ℝ))*total w P ≤ total w (available b i M w P) := by
  classical
  have hb0 : 0 < b := by omega
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb0
  obtain ⟨i,hi⟩ := WeightClasses.light_offset hb0 P (fun e => (w e:ℝ))
  let K := P.filter (fun e => WeightClasses.kept b i (Int.log b (w e:ℝ)))
  let Q := available b i M w P
  have hKP : K ⊆ P := filter_subset _ _
  have hQK : Q ⊆ K := by
    intro e he
    have hh := mem_filter.mp he
    exact mem_filter.mpr ⟨hh.1,hh.2.1⟩
  have heq : P \ K = P.filter (fun e => WeightClasses.residue b hb0 (Int.log b (w e:ℝ))= i) := by
    ext e
    simp only [K,mem_sdiff,mem_filter,WeightClasses.kept_iff hb0]
    tauto
  have hdrop : total w (P \ K) ≤ total w P / b := by
    apply (le_div_iff₀ hbR).2
    rw [heq, mul_comm]
    exact hi
  have hsmall : total w (K \ Q) ≤ M/b := by
    apply WeightRetirement.discarded_weight (K \ Q) (fun e => (w e:ℝ)) n b hn hb0 M hm
      ((card_le_card ((sdiff_subset).trans hKP)).trans (comparator_size P hP))
    intro e he
    have ⟨heK,heQ⟩ := mem_sdiff.mp he
    have ⟨heP,hkeep⟩ := mem_filter.mp heK
    by_contra! hgt
    exact heQ (mem_filter.mpr ⟨heP,hkeep,hgt⟩)
  have hf1 : total w (P \ K)+total w K=total w P := sum_sdiff hKP
  have hf2 : total w (K \ Q)+total w Q=total w K := sum_sdiff hQK
  have hmax' : M/b ≤ total w P / b := div_le_div_of_nonneg_right hmax hbR.le
  refine ⟨i, ?_⟩
  change (1-2/(b:ℝ))*total w P ≤ total w Q
  have hid : (1-2/(b:ℝ))*total w P=total w P-2*(total w P/b) := by ring
  rw [hid]
  linarith

/-- Summing a per-block approximation does not require disjointness
between matchings in different blocks. -/
private theorem sum_bands {E : Type*} (P A : Finset E) (band : E → ℤ)
    (f : E → ℝ) (α : ℝ)
    (h : ∀ k, α*(∑ e ∈ P with band e=k, f e) ≤ ∑ e ∈ A with band e=k, f e) :
    α*(∑ e ∈ P, f e) ≤ ∑ e ∈ A, f e := by
  classical
  let ks := P.image band ∪ A.image band
  have hp : ∀ e ∈ P, band e ∈ ks := fun e he => mem_union_left _ (mem_image_of_mem _ he)
  have ha : ∀ e ∈ A, band e ∈ ks := fun e he => mem_union_right _ (mem_image_of_mem _ he)
  rw [← sum_fiberwise_of_maps_to hp f, ← sum_fiberwise_of_maps_to ha f, mul_sum]
  exact sum_le_sum (fun k _ => h k)


/-- Deterministic assembly for the graph model. The sole approximation
premise is the bounded-integer algorithm's guarantee on each live block
after multiplying back by that block's rounding unit. A returned edge
must lie in the graph and its retained residue, and each output band
must be a matching. No cross-band disjointness is assumed. -/
theorem arbitrary_weight_reduction {b : ℕ} (hb : 20 ≤ b) (hn : 0 < n)
    (G P : Finset (Edge n)) (w : Edge n → ℚ) (Psub : P ⊆ G) (hP : IsMatching P)
    (hpos : ∀ e ∈ G, 0 < w e) (M : ℝ) (hm : 0 ≤ M) (hmax : M ≤ total w P)
    (out : Fin b → List (Edge n))
    (hout : ∀ i, (out i).toFinset ⊆ G)
    (hkeep : ∀ i e, e ∈ out i → WeightClasses.kept b i (Int.log b (w e:ℝ)))
    (hmatch : ∀ i j, IsMatching ((out i).toFinset.filter (fun e => WeightModel.blockId b i w e = j)))
    (happrox : ∀ (i : Fin b) (j : ℤ), (1-5/(b:ℝ)) *
      (∑ e ∈ (available b i M w P) with WeightModel.blockId b i w e = j, rounded b i w e) ≤
      ∑ e ∈ (out i).toFinset with WeightModel.blockId b i w e = j, rounded b i w e) :
    ∃ i : Fin b, Feasible G (WeightModel.merge b i w (out i)) ∧
       (1-10/(b:ℝ))*total w P ≤ total w (WeightModel.merge b i w (out i)) := by
  classical
  have hb1 : 1 < b := by omega
  have hbR : (20:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b:ℝ) := by linarith
  have hbm : 0 < (b:ℝ)-1 := by linarith
  obtain ⟨i,hi⟩ := exists_good_available hb1 hn w P hP M hm hmax
  let Q := available b i M w P
  let A := (out i).toFinset
  let S := WeightModel.merge b i w (out i)
  obtain ⟨hS,hwgt⟩ := WeightModel.merge_spec hb1 i w (out i)
    (fun e he => hpos e (hout i (List.mem_toFinset.mpr he))) (hkeep i) (hmatch i)
  refine ⟨i,⟨hS.1.trans (hout i),hS.2⟩,?_⟩
  change (1-10/(b:ℝ))*total w P ≤ total w S
  have hmerge : total w A ≤ (1+2/((b:ℝ)-1))*total w S := by
    have H := (Rat.cast_le (K := ℝ)).2 hwgt
    push_cast at H
    simpa only [cast_weight] using H
  let α := 1-5/(b:ℝ)
  let β := 1-1/(b:ℝ)
  let γ := 1-2/(b:ℝ)
  let d := 1+2/((b:ℝ)-1)
  have hα : 0 ≤ α := sub_nonneg.mpr ((div_le_iff₀ hb0).2 (by linarith))
  have hβ : 0 ≤ β := sub_nonneg.mpr ((div_le_iff₀ hb0).2 (by linarith))
  have hd : 0 < d := by dsimp [d]; positivity
  have hQ : β*total w Q ≤ ∑ e ∈ Q, rounded b i w e := by
    unfold total
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have ⟨heP,hpass⟩ := mem_filter.mp he
    exact (rounded_bounds hb1 i w e (hpos e (Psub heP)) hpass.1).1
  have hA : (∑ e ∈ A, rounded b i w e) ≤ total w A := by
    apply sum_le_sum
    intro e he
    exact (rounded_bounds hb1 i w e (hpos _ (hout i he)) (hkeep i e (List.mem_toFinset.mp he))).2
  have hband := sum_bands Q A (WeightModel.blockId b i w) (rounded b i w) α (happrox i)
  have H : (α*β*γ)*total w P ≤ d*total w S := calc
    _ = α*(β*(γ*total w P)) := by ring
    _ ≤ α*(β*total w Q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hβ) hα
    _ ≤ α*(∑ e ∈ Q, rounded b i w e) := mul_le_mul_of_nonneg_left hQ hα
    _ ≤ ∑ e ∈ A, rounded b i w e := hband
    _ ≤ total w A := hA
    _ ≤ _ := hmerge
  calc
    _ ≤ ((α*β*γ)/d)*total w P :=
      mul_le_mul_of_nonneg_right (WeightClasses.final_factor hbR) (hm.trans hmax)
    _ = ((α*β*γ)*total w P)/d := by ring
    _ ≤ total w S := (div_le_iff₀ hd).2 (by simpa only [mul_comm d] using H)

end
end MatchingPTAS.WeightAssembly
