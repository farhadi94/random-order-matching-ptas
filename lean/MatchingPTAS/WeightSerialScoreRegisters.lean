import MatchingPTAS.WeightRouterPowerSchedule
import MatchingPTAS.WeightSerialCandidateScore

/-! A single pass over the edges of a candidate evaluates its score. Each
iteration computes the best label for the current edge and adds it to a
running fraction. No list of accumulated fractions is materialized. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial

private def finishProduct {m n : ℕ} (z : WithGates (MultiplyRow m)) (full : z.result.used = n) :
    WithGates (Word (m+n)) := ⟨full ▸ z.result.acc, z.gates⟩

private def packedProduct {m n : ℕ} (a : Word m) (b : Word n) : WithGates (Word (m+n)) :=
  let z := serialProduct a (highBits b)
  have h : z.result.used = n := (product_digit_width ..).trans (high_length b)
  finishProduct z h

private theorem packed_product {m n : ℕ} (a : Word m) (b : Word n) :
    packedProduct a b = times a b := by
  unfold packedProduct
  simp only [product_registers]
  rfl

def extendInRegisters {w : ℕ} (x : Fraction) (r : Word w × Word w) : WithGates Fraction :=
  let a := packedProduct x.num r.2
  let b := packedProduct x.den r.1
  let d := packedProduct x.den r.2
  let z := plus (widen a.result) (widen b.result) false
  ⟨⟨x.width+w+1,z.result.1,widen d.result⟩,a.gates+b.gates+d.gates+z.gates⟩

theorem extend_in_registers {w : ℕ} (x : Fraction) (r : Word w × Word w) :
    extendInRegisters x r = extendRatio x r := by
  simp only [extendInRegisters, packed_product, extendRatio]

def scanScore {α : Type} {w : ℕ} (get : α → WithGates (Word w × Word w)) :
    List α → Fraction → ℕ → WithGates Fraction
  | [], x, spent => ⟨x,spent⟩
  | e::es, x, spent =>
    let r := get e
    let next := extendInRegisters x r.result
    scanScore get es next.result (spent+r.gates+next.gates)

theorem scan_score {α : Type} {w : ℕ} (get : α → WithGates (Word w × Word w))
    (es : List α) (x : Fraction) (spent : ℕ) :
    let labels := es.map get
    scanScore get es x spent =
      sumWeights (labels.map WithGates.result) x (spent+(labels.map WithGates.gates).sum) := by
  induction es generalizing spent x with
  | nil => simp [scanScore, sumWeights]
  | cons e es ih =>
    simp only [scanScore,extend_in_registers, List.map_cons, List.sum_cons, sumWeights, ih]
    congr 1 <;> omega

private theorem sum_spent {w : ℕ} (rs : List (Word w × Word w)) (x : Fraction) (s : ℕ) :
    ∀t, sumWeights rs x (s+t) =
      ⟨(sumWeights rs x t).result,s+(sumWeights rs x t).gates⟩ := by
  induction rs generalizing x s with
  | nil => intro t; rfl
  | cons r rs ih =>
    intro t
    simp only [sumWeights]
    rw [Nat.add_assoc, ih]

theorem scan_score_from_zero {α : Type} {w : ℕ} (get : α → WithGates (Word w × Word w))
    (es : List α) :
    let labels := es.map get
    let z := sumWeights (labels.map WithGates.result) zeroRatio 0
    scanScore get es zeroRatio 0 = ⟨z.result,(labels.map WithGates.gates).sum+z.gates⟩ := by
  intro labels z
  rw [scan_score]
  change sumWeights (labels.map WithGates.result) zeroRatio (0+(labels.map WithGates.gates).sum) = _
  rw [Nat.zero_add, ← Nat.add_zero (labels.map WithGates.gates).sum, sum_spent]
  simp [z]

theorem serial_score_candidate {n v w : ℕ} (ids : n≤2^v)
    (encode : Record n → WithGates (Word w × Word w)) (offers : List (Record n))
    (es : List (Edge n)) :
    scanScore (fun e => lowerScan ids e encode offers) es zeroRatio 0 =
      scoreCandidate ids encode offers es := by
  exact scan_score_from_zero _ _

theorem scan_score_width {α : Type} {w : ℕ} (get : α → WithGates (Word w × Word w))
    (es : List α) (x : Fraction) (spent : ℕ) :
    (scanScore get es x spent).result.width = x.width+es.length*(w+1) := by
  induction es generalizing x spent with
  | nil => simp [scanScore]
  | cons e es ih =>
    simp only [scanScore, ih, extendInRegisters, List.length_cons]
    ring

/-- At every digit of the three multiplications retain both input fractions
and room for all three product outputs, in addition to the serial adder and
its product register. -/
theorem score_digit_storage {w : ℕ} (x : Fraction) (word : Word x.width) (factor : Word w)
    (before after : List Bool) (split : highBits factor=before++after) :
    let z := serialProduct word before
    2*(x.width+w)+3*(x.width+w+1) +
      (x.width+w+(x.width+z.result.used)+3*(x.width+z.result.used+1)+1) ≤
      10*(x.width+w+1)+4 := by
  have h := product_prefix_storage word factor before after split
  dsimp only
  omega

theorem score_run_storage {α : Type} {w : ℕ} (get : α → WithGates (Word w × Word w))
    (seen : List α) (m : ℕ) (more : seen.length<m) :
    let x := (scanScore get seen zeroRatio 0).result
    10*(x.width+w+1)+4 ≤ 10*(1+m*(w+1))+4 := by
  dsimp only
  rw [scan_score_width]
  have h := Nat.mul_le_mul_right (w+1) (show seen.length+1 ≤ m by omega)
  simp only [Nat.add_mul, Nat.one_mul, zeroRatio] at *
  omega

end MatchingPTAS.WeightBlocks
