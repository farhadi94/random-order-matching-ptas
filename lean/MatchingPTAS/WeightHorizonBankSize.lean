import MatchingPTAS.WeightHorizonDispatch
import MatchingPTAS.WeightSerialClass
import MatchingPTAS.ResourceSerialChoose

/-! Compute the exact number of length guesses from public rational data.
The formal specification uses a ceiling of a logarithm. The implementation
counts powers strictly below the integer upper bound on stream length. -/
namespace MatchingPTAS.UnknownLength
open Resources.Serial WeightBlocks Finset

def gridPowerTest {k l : ℕ} (u d : Word k) (m : Word l) (j : ℕ) : WithGates Bool :=
  let a := powerWord u j
  let b := powerWord d j
  let f : Fraction := ⟨powerWidth k j,a.result,b.result⟩
  let goal : Fraction := ⟨l,m,fromNat l 1⟩
  let le := atMost goal f
  let lt := gNot le.result
  ⟨lt.result,a.gates+b.gates+le.gates+lt.gates⟩

def gridPowerCost (k l j : ℕ) :=
  let w := 1+j*k
  2*(5*j*k*w)+(20*w+6)*(l+w)+1

theorem grid_power_test {k l : ℕ} (u d : Word k) (m : Word l) (j : ℕ)
    (pos : 0<val d) (room : 1<2^l) :
    let f := (val u:ℚ)/val d
    let c := gridPowerTest u d m j
    (c.result=true ↔ f^j<(val m:ℚ)) ∧ c.gates≤gridPowerCost k l j := by
  intro f c
  let p : Fraction := ⟨powerWidth k j,(powerWord u j).result,(powerWord d j).result⟩
  let g : Fraction := ⟨l,m,fromNat l 1⟩
  have dpos : 0<val p.den := by
    change 0<val (powerWord d j).result
    rw [(power_word ..).1]
    exact Nat.pow_pos pos
  have one := fromNat_val l 1 room
  have gpos : 0<val g.den := by simpa [g,one]
  obtain ⟨cmp,bill⟩ := compare_fraction g p gpos dpos
  have rep : p.value=f^j := by
    simp only [p,Fraction.value,(power_word ..).1,f,div_pow,Nat.cast_pow]
  have target : g.value=(val m:ℚ) := by simp [g,Fraction.value,one]
  constructor
  · change (!(atMost g p).result)=true ↔ _
    rw [cmp,rep,target]
    simp
  · change (powerWord u j).gates+(powerWord d j).gates+(atMost g p).gates+1≤_
    change (atMost g p).gates≤(20*(powerWidth k j)+6)*(l+powerWidth k j) at bill
    rw [power_width] at bill
    unfold gridPowerCost
    nlinarith only [(power_word u j).2,(power_word d j).2,bill]

def countBankRows {k l : ℕ} (u d : Word k) (m : Word l) (v J : ℕ) : WithGates (Word v) :=
  let a := countThresholds v (gridPowerTest u d m) J
  let b := countNext a.result
  ⟨b.result.1,a.gates+b.gates⟩

theorem count_bank_rows {k l : ℕ} (n K v : ℕ) (u d : Word k) (m : Word l)
    (pos : 0<val d) (room : 1<2^l) (top : val m = max 1 (n*n))
    (f : ℚ) (repr : (val u:ℚ)/val d=f) (ratio : 1<f) (double : 2≤f^K)
    (width : K*(Nat.log 2 (max 1 (n*n))+1)+1<2^v) :
    let J := K*(Nat.log 2 (max 1 (n*n))+1)
    let c := countBankRows u d m v J
    val c.result=bankSize n (f:ℝ) ∧ c.gates≤J*(gridPowerCost k l J+5*v)+5*v := by
  intro J c
  let a:=countThresholds v (gridPowerTest u d m) J
  have lim (j : ℕ) (hj : j<J) : (gridPowerTest u d m j).gates≤gridPowerCost k l J := by
    apply (grid_power_test u d m j pos room).2.trans
    dsimp [gridPowerCost]
    gcongr
  obtain ⟨amount,work⟩ := count_thresholds v (gridPowerTest u d m) J _ (by dsimp [J];omega) lim
  have cap : val a.result≤J := amount.le.trans ((card_le_card (filter_subset _ _)).trans_eq (card_range _))
  have ⟨next,inc⟩ := count_next a.result (by change J+1<2^v at width;omega)
  have rows : ((range J).filter (fun i=>(gridPowerTest u d m i).result))=
      ((range J).filter (fun i=>f^i<(max 1 (n*n):ℕ))) := by
    ext i
    have t:=(grid_power_test u d m i pos room).1
    simp only [mem_filter]
    rw [t,repr,top]
  refine ⟨?_,?_⟩
  · change val (countNext a.result).result.1=_
    rw [next, show val a.result = _ from amount,rows,←public_size_eq n K f ratio double]
    rfl
  · change a.gates+(countNext a.result).gates≤_
    rw [inc]
    exact Nat.add_le_add_right work _

end MatchingPTAS.UnknownLength
