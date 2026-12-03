import MatchingPTAS.ResourceSerialView
import MatchingPTAS.CausalProgramRecipe
/-! # The actual original-weight and cut classifier at the bit level
The variable-width original record is always the multiplicand and its public
threshold is the smaller multiplier. This keeps the cost linear in the
original record precision at fixed public parameters. -/
namespace MatchingPTAS.Resources.Serial
open CausalCall

def threshold (B C : ℕ) (weight limit : ℚ) : WithGates Bool :=
  if limit.num<0 then ⟨true,0⟩ else
    let l:=times (fromNat B weight.den) (fromNat C limit.num.natAbs)
    let r:=times (fromNat B weight.num.natAbs) (fromNat C limit.den)
    let sub:=difference r.result l.result
    ⟨sub.result.2,l.gates+r.gates+sub.gates⟩

theorem threshold_spec (B C : ℕ) (weight limit : ℚ) (pos : 0≤weight)
    (wn : weight.num.natAbs<2^B) (wd : weight.den<2^B)
    (ln : limit.num.natAbs<2^C) (ld : limit.den<2^C) :
    (threshold B C weight limit).result=decide (limit≤weight) ∧
    (threshold B C weight limit).gates≤(10*C+6)*(B+C) := by
  by_cases neg : limit.num<0
  · have below : limit≤weight:=(Rat.num_neg.mp neg).le.trans pos
    simp [threshold,neg,below]
  · let l:=times (fromNat B weight.den) (fromNat C limit.num.natAbs)
    let r:=times (fromNat B weight.num.natAbs) (fromNat C limit.den)
    obtain ⟨lval,lg⟩:=times_spec (fromNat B weight.den) (fromNat C limit.num.natAbs)
    obtain ⟨rval,rg⟩:=times_spec (fromNat B weight.num.natAbs) (fromNat C limit.den)
    rw [fromNat_val _ _ wd,fromNat_val _ _ ln] at lval
    rw [fromNat_val _ _ wn,fromNat_val _ _ ld] at rval
    obtain ⟨cmp,_,g⟩:=difference_spec r.result l.result
    have order : val l.result≤val r.result ↔ limit≤weight := by
      rw [show val l.result=_ from lval,show val r.result=_ from rval,Rat.le_iff]
      have h1:=Int.natAbs_of_nonneg (Rat.num_nonneg.mpr pos)
      have h2:=Int.natAbs_of_nonneg (le_of_not_gt neg)
      rw [←h1,←h2];rw [mul_comm weight.den];exact_mod_cast Iff.rfl
    simp only [threshold,neg,↓reduceIte]
    constructor
    · apply Bool.eq_iff_iff.mpr;exact (cmp.trans order).trans (by simp)
    · change l.gates+r.gates+(difference r.result l.result).gates≤_
      change l.gates≤_ at lg
      change r.gates≤_ at rg
      rw [g];nlinarith only [lg,rg]

def classify {n v : ℕ} (ids : n≤2^v) (cut : Vertices n) (B C : ℕ) (limit : ℚ) (x : Record n) : WithGates Bool :=
  let l:=readVertex ids cut x.edge.lo
  let h:=readVertex ids cut x.edge.hi
  let cross:=gXor l.result h.result
  let weight:=threshold B C x.weight limit
  let ans:=gAnd cross.result weight.result
  ⟨ans.result,l.gates+h.gates+cross.gates+weight.gates+ans.gates⟩

theorem classify_route {n k b v} (ids : n≤2^v) (cut : Fin k→Fin b) (limit : Fin k→ℚ)
    (χ : Vector (Finset (Fin n)) b) (j : Fin k) (s : Vertices n) (row : s.rows.toFinset=χ[(cut j).val])
    (B C : ℕ) (x : Record n) (wn : x.weight.num.natAbs<2^B) (wd : x.weight.den<2^B)
    (ln : (limit j).num.natAbs<2^C) (ld : (limit j).den<2^C) :
    (classify ids s B C (limit j) x).result=routePrice cut limit χ j x ∧
    (classify ids s B C (limit j) x).gates≤2*(n*(3*v))+(10*C+6)*(B+C)+2 := by
  obtain ⟨semantic,cost⟩:=threshold_spec B C x.weight (limit j) x.positive.le wn wd ln ld
  have read (u : Fin n) : (readVertex ids s u).result=cutBit χ (cut j) u := by
    apply Bool.eq_iff_iff.mpr
    rw [(read_vertex ids s u).1];simp [cutBit,←row]
  constructor
  · simp only [classify,read,semantic,routePrice,gAnd,gXor]
    cases cutBit χ (cut j) x.edge.lo <;> cases cutBit χ (cut j) x.edge.hi <;> by_cases ok : limit j≤x.weight <;> simp [ok]
  · have a:=(read_vertex ids s x.edge.lo).2
    have b:=(read_vertex ids s x.edge.hi).2
    simp only [classify,gAnd,gXor];omega

end MatchingPTAS.Resources.Serial
