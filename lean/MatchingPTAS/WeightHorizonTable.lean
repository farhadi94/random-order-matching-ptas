import MatchingPTAS.WeightHorizonCircuit

/-! Build every resident horizon from its index using integer words.
Even the unused guesses beyond the end of the stream fit the same
public register width. -/
namespace MatchingPTAS.UnknownLength
open Resources Resources.Serial LengthGrid

theorem horizon_upper {K : ℕ} (j : ℕ) : horizon K j ≤ 2^j := by
  induction j with
  | zero => simp [horizon]
  | succ j ih =>
    have pos : 0<horizon K j := (by simp [horizon] : 0<horizon K 0).trans_le
      ((horizon_increasing K).monotone (Nat.zero_le _))
    have step := Nat.div_le_self (horizon K j - 1) K
    simp only [horizon, stride, pow_succ]
    omega

def computeHorizon {k : ℕ} (w : ℕ) (d : Word k) : ℕ → WithGates (Word w)
  | 0 => ⟨fromNat w 1,0⟩
  | j+1 =>
    let prev := computeHorizon w d j
    let next := horizonWord d prev.result
    ⟨next.result,prev.gates+next.gates⟩

theorem compute_horizon {k : ℕ} (w : ℕ) (d : Word k) (pos : 0<val d) (j : ℕ) (fit : j<w) :
    let f := 1+1/(val d:ℝ)
    let z := computeHorizon w d j
    val z.result=lengthAt f j ∧ z.gates=j*(6*w+w*(6*(k+1))+5*w) := by
  induction j with
  | zero =>
    simp only [computeHorizon, lengthAt, Nat.zero_mul]
    exact ⟨fromNat_val _ _ (Nat.one_lt_two_pow_iff.mpr fit.ne'),trivial⟩
  | succ j ih =>
    let p := computeHorizon w d j
    obtain ⟨v,c⟩ := ih (by omega)
    have valp : val p.result=horizon (val d) j := v.trans (implemented_horizons pos j).symm
    have live : 0<val p.result := by
      rw [valp]
      exact (by simp [horizon] : 0<horizon (val d) 0).trans_le ((horizon_increasing _).monotone (Nat.zero_le _))
    have room : val p.result+(val p.result-1)/val d+1<2^w := by
      rw [valp, Nat.add_assoc]
      exact (horizon_upper (K:=val d) (j+1)).trans_lt (Nat.pow_lt_pow_right (by decide) fit)
    obtain ⟨exactValue,g⟩ := horizon_word d p.result pos live room
    change val (horizonWord d p.result).result = _ ∧ p.gates+(horizonWord d p.result).gates=_
    rw [exactValue, show val p.result=_ from v, show p.gates=_ from c, g]
    exact ⟨rfl,by ring⟩

theorem total_horizon_table {k : ℕ} (d : Word k) (pos : 0<val d) (j : ℕ) :
    let w := j+1
    let rows := fun i : Fin j => computeHorizon w d i.val
    (∀i, val (rows i).result=lengthAt (1+1/(val d:ℝ)) i.val) ∧
      (∑i,(rows i).gates) ≤ j^2*(6*w+w*(6*(k+1))+5*w) := by
  intro w rows
  have law (i : Fin j) := compute_horizon w d pos i.val (show i.val<w by dsimp [w]; omega)
  refine ⟨fun i=>(law i).1,?_⟩
  let c:=6*w+w*(6*(k+1))+5*w
  calc
    _ ≤ ∑_i : Fin j, j*c := Finset.sum_le_sum (fun i _=> (law i).2.le.trans (Nat.mul_le_mul_right _ i.isLt.le))
    _ = _ := by simp [c,pow_two,Nat.mul_assoc]

end MatchingPTAS.UnknownLength
