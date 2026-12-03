import MatchingPTAS.WeightHorizonCircuit
import MatchingPTAS.PrefixBank

/-! Controller for a bank of length guesses. The state update uses one
ripple increment, one buffer test and one comparison per resident copy.
The child machines can have different state types. -/
namespace MatchingPTAS.UnknownLength
open Resources.Serial Finset

def countNext {w : ℕ} (count : Word w) := plus count (zero w) true

theorem count_next {w : ℕ} (count : Word w) (room : val count+1<2^w) :
    val (countNext count).result.1=val count+1 ∧ (countNext count).gates=5*w := by
  have h := plus_value count (zero w) true
  simp only [val_zero, Nat.add_zero, bit, if_true] at h
  have no : (countNext count).result.2=false := by
    cases e : (countNext count).result.2
    · rfl
    · change _+_*bit (countNext count).result.2=_ at h
      simp [e,bit] at h
      omega
  change val (countNext count).result.1+2^w*bit (countNext count).result.2=val count+1 at h
  rw [no] at h
  exact ⟨by simpa [bit] using h, plus_gates ..⟩

def bankControl {w j : ℕ} (count cap : Word w) (lengths : Fin j → Word w) :=
  let keep := below count cap
  let active := fun i => below count (lengths i)
  let next := countNext count
  (⟨(next.result.1,keep.result,fun i=> (active i).result),
      next.gates+keep.gates+∑i,(active i).gates⟩ : WithGates (Word w × Bool × (Fin j → Bool)))

theorem bank_control {w j : ℕ} (count cap : Word w) (lengths : Fin j→Word w)
    (room : val count+1<2^w) :
    let p := bankControl count cap lengths
    val p.result.1=val count+1 ∧ p.result.2.1=decide (val count<val cap) ∧
      (∀i,p.result.2.2 i=decide (val count<val (lengths i))) ∧
      p.gates=5*w+(j+1)*(6*w+1) := by
  obtain ⟨v,c⟩ := count_next count room
  refine ⟨v,(below_spec ..).1,fun _=>(below_spec ..).1,?_⟩
  simp only [bankControl, c, (below_spec ..).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

noncomputable def controlledStep {w j n : ℕ} (A : Fin j → OnePass n)
    (limit : Word w) (lengths : Fin j → Word w) (count : Word w)
    (s : BankState A) (e : Record n) : PMF (BankState A) :=
  let c := bankControl count limit lengths
  (drawFamily (fun i=>(A i).State) (fun i=>if c.result.2.2 i then (A i).step (s.branch i) e
    else PMF.pure (s.branch i))).map (fun rows=>⟨val c.result.1,
      if c.result.2.1 then s.buf++[e] else s.buf, rows⟩)

theorem controlled_step {w j n : ℕ} (A : Fin j → OnePass n) (N : Fin j→ℕ)
    (cap : ℕ) (limit : Word w) (lengths : Fin j → Word w) (count : Word w)
    (s : BankState A) (e : Record n) (room : val count+1<2^w)
    (state : val count=s.count) (limit_ok : val limit=cap) (length_ok : ∀i,val (lengths i)=N i) :
    controlledStep A limit lengths count s e=bankStep A N cap s e := by
  obtain ⟨v,k,go,_⟩:=bank_control count limit lengths room
  simp only [controlledStep,bankStep,bufferNext,v,k,go,state,limit_ok,length_ok,decide_eq_true_eq]

end MatchingPTAS.UnknownLength
