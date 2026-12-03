import MatchingPTAS.WeightRandomOrderPTAS

/-! Instantiate the guarantee with the width of the supplied binary input.
Every positive rational also has a canonical choice of input words. -/
namespace MatchingPTAS
open Resources Resources.Serial WeightBlocks
open CausalCall (streamLog)

namespace Record
variable {n : ℕ}

/-- A reduced numerator and denominator, padded to the longer field. -/
def inputWords (x : Record n) : InputFraction n :=
  let u := x.weight.num.natAbs
  let d := x.weight.den
  let w := indexBits (max u d)
  have room : max u d < 2^w := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have numerator := fromNat_val w u ((le_max_left u d).trans_lt room)
  have denominator := fromNat_val w d ((le_max_right u d).trans_lt room)
  ⟨x.edge, w, fromNat w u, fromNat w d,
    numerator.symm ▸ Int.natAbs_pos.mpr (Rat.num_pos.mpr x.positive).ne',
    denominator.symm ▸ x.weight.den_pos⟩

theorem inputWords_record (x : Record n) : x.inputWords.record = x := by
  let u := x.weight.num.natAbs
  let d := x.weight.den
  let w := indexBits (max u d)
  have room : max u d < 2^w := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  apply (Record.mk.injEq ..).mpr
  refine ⟨rfl, ?_⟩
  change (val (fromNat w u) : ℚ) / val (fromNat w d) = x.weight
  rw [fromNat_val _ _ ((le_max_left u d).trans_lt room),
      fromNat_val _ _ ((le_max_right u d).trans_lt room)]
  dsimp only [u, d]
  rw [← Int.cast_natCast (R := ℚ), Int.natAbs_of_nonneg (Rat.num_pos.mpr x.positive).le]
  exact x.weight.num_div_den

end Record

/-- The supplied words determine the space and time parameters. The empty
stream uses the convention B = 1 from the manuscript. -/
def inputFieldWidth {n : ℕ} (G : GraphInput n) (encode : Record n → InputFraction n) :=
  max 1 (G.records.sup fun x => (encode x).width)

theorem OnlineGuarantee.on_words {n ds dt : ℕ} {p : StreamingProgram n}
    {ε δ Cs Ct : ℝ} (result : OnlineGuarantee p p.runInput ε δ Cs Ct ds dt)
    (G : GraphInput n) (encode : Record n → InputFraction n)
    (correct : ∀x ∈ G.records, (encode x).record = x) :
    let B := inputFieldWidth G encode
    let Λ := streamLog n δ
    let out := uniformInputRun G encode p.runInput
    (∀z ∈ out.support, Feasible G.edges z.value ∧
      (z.peak : ℝ) ≤ Cs*n*Λ^ds*(B+Λ) ∧ (z.work : ℝ) ≤ Ct*((n:ℝ)+B+Λ)^dt) ∧
      1-δ ≤ (out.toOuterMeasure {z | G.good ε z.value}).toReal := by
  apply (result.input G encode (inputFieldWidth G encode) ?_ correct).2
  intro x hx
  exact (Finset.le_sup (f := fun y => (encode y).width) hx).trans (le_max_right ..)

end MatchingPTAS
