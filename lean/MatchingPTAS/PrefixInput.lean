import MatchingPTAS.Stream
import MatchingPTAS.SmallMatching
import MatchingPTAS.PrefixOrders

/-! Restricted record inputs and the exact weight carried by the records of
a fixed benchmark matching. All comparisons use the physical edge weights. -/
namespace MatchingPTAS.UnknownLength
open Finset PrefixOrders
variable {n : ℕ}

def edgeSet (S : Finset (Record n)) := S.image Record.edge
theorem edgeSet_records (G : GraphInput n) : edgeSet G.records=G.edges := by
  ext e
  constructor
  · intro he; obtain ⟨x,hx,rfl⟩ := mem_image.mp he; exact ((G.mem_records x).mp hx).1
  · intro he
    let x : Record n := ⟨e,G.w e,G.positive e he⟩
    exact mem_image.mpr ⟨x,(G.mem_records x).mpr ⟨he,rfl⟩,rfl⟩

theorem record_injective (G : GraphInput n) : Set.InjOn (Record.edge (n:=n)) (G.records : Set (Record n)) := by
  intro x hx y hy h
  have hω : x.weight=y.weight := ((G.mem_records x).mp hx).2.trans ((congrArg G.w h).trans
    ((G.mem_records y).mp hy).2.symm)
  cases x; cases y; cases h; cases hω; rfl

def restrict (G : GraphInput n) (S : Finset (Record n)) (valid : S ⊆ G.records) : GraphInput n :=
  ⟨edgeSet S,G.w,fun e he => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact G.positive _ ((G.mem_records x).mp (valid hx)).1⟩

theorem records_restrict (G : GraphInput n) (S : Finset (Record n)) (valid : S ⊆ G.records) :
    (restrict G S valid).records=S := by
  ext x
  rw [(restrict G S valid).mem_records]
  constructor
  · rintro ⟨he,hw⟩
    obtain ⟨y,hy,heq⟩ := mem_image.mp he
    have hx : x ∈ G.records := (G.mem_records x).mpr
      ⟨heq ▸ ((G.mem_records y).mp (valid hy)).1,hw⟩
    exact (record_injective G (valid hy) hx heq) ▸ hy
  · intro hx
    exact ⟨mem_image_of_mem _ hx,((G.mem_records x).mp (valid hx)).2⟩

theorem records_card (G : GraphInput n) : G.records.card=G.edges.card := by simp [GraphInput.records]

noncomputable def recordWeight (P : Finset (Edge n)) (x : Record n) : ℝ :=
  if x.edge ∈ P then (x.weight:ℝ) else 0

theorem recordWeight_sum (G : GraphInput n) (P : Finset (Edge n)) (S : Finset (Record n))
    (hS : S ⊆ G.records) :
    (∑ x ∈ S, recordWeight P x) = (weight G.w (P ∩ edgeSet S):ℝ) := by
  classical
  have inj := (record_injective G).mono (show (S:Set (Record n)) ⊆ ↑G.records from hS)
  have hsum : (∑ e ∈ P ∩ edgeSet S, (G.w e:ℝ)) = ∑ x ∈ S, recordWeight P x := by
    have hf : P ∩ edgeSet S = (edgeSet S).filter (· ∈ P) := by ext; simp [and_comm]
    rw [hf,sum_filter]
    unfold edgeSet
    rw [sum_image inj]
    exact sum_congr rfl (fun x hx => by rw [recordWeight,((G.mem_records x).mp (hS hx)).2])
  rw [← hsum]
  exact (map_sum (Rat.castHom ℝ) G.w (P ∩ edgeSet S)).symm

theorem prefix_benchmark (G : GraphInput n) (P : Finset (Edge n)) (hp : Feasible G.edges P)
    (T : Finset (Record n)) (ht : T ⊆ G.records) :
    (weight G.w P:ℝ) ≤ (optimumWeight (edgeSet (G.records \ T)) G.w:ℝ) +
      ∑ x ∈ T, recordWeight P x := by
  have all : (∑ x ∈ G.records, recordWeight P x) = (weight G.w P:ℝ) := by
    rw [recordWeight_sum G P _ (Subset.rfl),edgeSet_records,inter_eq_left.mpr hp.1]
  have split := sum_sdiff ht (f := recordWeight P)
  rw [all,recordWeight_sum G P _ sdiff_subset] at split
  have hP := (optimumMatching_spec (edgeSet (G.records \ T)) G.w).2
    (P ∩ edgeSet (G.records \ T)) ⟨inter_subset_right,hp.2.mono inter_subset_left⟩
  have hreal := (Rat.cast_le (K := ℝ)).mpr hP
  unfold optimumWeight
  linarith only [split,hreal]

/-- For a bounded positive integer-weight input its optimum in weight also
controls the size of a full-input buffer. Only the lower weight bound one
is used. -/
theorem weight_buffer (G : GraphInput n) (unit : ∀ e ∈ G.edges, 1 ≤ G.w e) :
    (G.edges.card:ℝ) ≤ 2*n*(optimumWeight G.edges G.w:ℝ) := by
  let M := optimumMatching G.edges (fun _ => 1)
  have hf : Feasible G.edges M := (optimumMatching_spec _ _).1
  have hm (Q) (hq : Feasible G.edges Q) : Q.card ≤ M.card := by
    have h := (optimumMatching_spec G.edges (fun _ => 1)).2 Q hq
    rw [unitWeight,unitWeight] at h
    exact_mod_cast h
  have buffer := small_matching_buffer hf hm
  have wt : (M.card:ℚ) ≤ weight G.w M := by
    rw [← unitWeight M]; exact sum_le_sum (fun e he => unit e (hf.1 he))
  have hmass := wt.trans ((optimumMatching_spec G.edges G.w).2 M hf)
  have hreal : (M.card:ℝ) ≤ (optimumWeight G.edges G.w:ℝ) := by
    unfold optimumWeight
    exact_mod_cast hmass
  exact (show (G.edges.card:ℝ) ≤ 2*n*(M.card:ℝ) by exact_mod_cast buffer).trans
    (mul_le_mul_of_nonneg_left hreal (by positivity))

/-- Integrating a bounded order observable against the actual mass function
on the physical record permutations equals the finite uniform order mean. -/
theorem input_order_mean (G : GraphInput n) (f : List (Record n) → ℝ) :
    (∑ q ∈ G.orders, (G.uniformOrder q).toReal * f q)=orderMean G.records f := by
  have fixed (q) (hq : q ∈ G.orders) :
      (G.uniformOrder q).toReal=((G.edges.card.factorial:ℝ)⁻¹) := by
    rw [G.uniformOrder_mass q ((G.mem_orders q).mp hq)]
    simp
  rw [sum_congr rfl (fun q hq => congrArg (· * f q) (fixed q hq)),←mul_sum]
  unfold orderMean
  rw [records_card,div_eq_mul_inv,mul_comm]
  rfl

end MatchingPTAS.UnknownLength
