import MatchingPTAS.ResourceDecoder

/-! # Explicit worst-case search bounds for decoding the archived matching -/
namespace MatchingPTAS.Resources
open Improvement
variable {n : ℕ}

/-- Canonical endpoint pairs bound the actual local edge-array size. -/
theorem induced_card (B : Finset (Edge n)) (s : Finset (Fin n)) :
    (inducedEdges B s).card ≤ s.card^2 := by
  have sub : (inducedEdges B s).card ≤ (s ×ˢ s).card :=
    Finset.card_le_card_of_injOn (fun e => (e.lo,e.hi))
      (fun _ he => Finset.mem_product.mpr (Finset.mem_filter.mp he).2)
      (fun e _ f _ eq => Edge.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  simpa [pow_two] using sub

/-- Cost of inspecting individual local subset masks. The cost is charged even
when a prior closure test could short-circuit the computation. -/
def probeCost {N : ℕ} (p : Fin N → Bool) (cost : Fin N → ℕ) (k : ℕ) (h : k≤N) : ℕ :=
  match k with
  | 0 => 0
  | k+1 =>
    let j : Fin N := ⟨k,h⟩
    cost j + if p j then 0 else probeCost p cost k (by omega)

theorem probeCost_le {N : ℕ} (p : Fin N → Bool) (cost : Fin N → ℕ) (A : ℕ) (hA : ∀i,cost i≤A)
    (k : ℕ) (h : k≤N) : probeCost p cost k h ≤ k*A := by
  induction k with
  | zero => simp [probeCost]
  | succ k ih =>
    rw [probeCost,Nat.succ_mul]
    split
    · have h := hA ⟨k,h⟩; omega
    · exact (Nat.add_le_add (hA _) (ih (by omega))).trans_eq (Nat.add_comm _ _)

def localMaskCost (B : Finset (Edge n)) (s : Finset (Fin n)) : ℕ := 2^(inducedEdges B s).card

theorem localMaskCost_le (B : Finset (Edge n)) {s : Finset (Fin n)} {L : ℕ} (size : s.card≤L) :
    localMaskCost B s ≤ 2^(L^2) := Nat.pow_le_pow_right (by decide)
      ((induced_card B s).trans (Nat.pow_le_pow_left size _))

/-- Sum of examined matching masks through the operational decoder. A winning
support is charged a second time when its matching is installed. -/
def decoderMaskCost (B : Finset (Edge n)) (w : Edge n → ℕ) (L fuel : ℕ) (M : Finset (Edge n)) : ℕ :=
  match fuel with
  | 0 => 0
  | k+1 =>
    probeCost (fun c => decide (offersGain B M w (region n L c)))
      (fun c => localMaskCost B (region n L c)) ((n+1)^L) le_rfl +
    match findRegion B M w L with
    | none => 0
    | some s => localMaskCost B s + decoderMaskCost B w L k (install B M w s)

theorem decoderMaskCost_le (B : Finset (Edge n)) (w : Edge n → ℕ) (L fuel : ℕ) (M : Finset (Edge n)) :
    decoderMaskCost B w L fuel M ≤ fuel * (((n+1)^L+1)*2^(L^2)) := by
  induction fuel generalizing M with
  | zero => simp [decoderMaskCost]
  | succ k ih =>
    rw [decoderMaskCost,Nat.succ_mul]
    have base := probeCost_le (fun c => decide (offersGain B M w (region n L c)))
      (fun c => localMaskCost B (region n L c)) (2^(L^2)) (fun c => localMaskCost_le B (region_le _ _))
      ((n+1)^L) le_rfl
    cases h : findRegion B M w L with
    | none =>
      simp only [Nat.add_zero]
      exact base.trans ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_left _ _))
    | some s =>
      have cap := localMaskCost_le B ((findRegion_spec B M w L).1 s h).2
      have rest := ih (install B M w s)
      nlinarith

end MatchingPTAS.Resources
