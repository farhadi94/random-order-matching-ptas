import MatchingPTAS.WeightHorizonCircuit
import MatchingPTAS.ResourceSerialROM

/-! Selection of the last completed stream-length guess at EOF. A sequential
scan keeps just one index, updating it whenever the horizon is at most the
observed count. -/
namespace MatchingPTAS.UnknownLength
open LengthGrid Resources Resources.Serial

def scanCompleted {w v : ℕ} (get : ℕ → Word w) (count : Word w)
    (rows : ℕ) (start : ℕ) (best : Word v) (spent : ℕ) : WithGates (Word v) :=
  match rows with
  | 0 => ⟨best,spent⟩
  | j+1 =>
    let test := difference count (get start)
    let choice := muxWord test.result.2 (fromNat v start) best
    scanCompleted get count j (start+1) choice.result (spent+test.gates+choice.gates)

theorem scan_completed {w v : ℕ} (get : ℕ → Word w) (count : Word w) (rows start last : ℕ)
    (best : Word v) (spent : ℕ) (fit : start+rows ≤ 2^v)
    (eligible : ∀j, start≤j → j<start+rows → (val (get j)≤val count ↔ j≤last)) :
    let s := scanCompleted get count rows start best spent
    val s.result = (if 0<rows ∧ start≤last then min last (start+rows-1) else val best) ∧
      s.gates = spent+rows*(6*w+4*v) := by
  induction rows generalizing start best spent with
  | zero => simp [scanCompleted]
  | succ rows ih =>
    let t := difference count (get start)
    let q := muxWord t.result.2 (fromNat v start) best
    have ⟨cmp,_,cg⟩ := difference_spec count (get start)
    have ⟨mux,mg⟩ := muxWord_exact t.result.2 (fromNat v start) best
    have e : t.result.2=true ↔ start≤last := cmp.trans (eligible start le_rfl (by omega))
    have chosen : val q.result = if start≤last then start else val best := by
      change val (muxWord _ _ _).result = _
      rw [mux]
      by_cases h : start≤last
      · simp only [e.mpr h, if_true, if_pos h, fromNat_val _ _ (by omega : start<2^v)]
      · have f : t.result.2 = false := Bool.eq_false_iff.mpr (fun z=>h (e.mp z))
        simp [f,h]
    obtain ⟨sem,cost⟩ := ih (start+1) q.result (spent+t.gates+q.gates) (by omega)
      (fun j a b=>eligible j (by omega) (by omega))
    change val (scanCompleted get count rows (start+1) q.result _).result = _ ∧
      (scanCompleted get count rows (start+1) q.result _).gates = _
    refine ⟨?_,?_⟩
    · rw [sem,chosen]
      split_ifs <;> omega
    · rw [cost, show t.gates=6*w from cg, show q.gates=4*v from mg]
      ring

theorem selected_horizon_word {w v : ℕ} (n : ℕ) (factor : ℝ) (hf : 1 < factor)
    (count : Word w) (nonempty : 0 < val count) (bound : val count≤n*n)
    (get : ℕ → Word w) (valid : ∀j<bankSize n factor, val (get j)=lengthAt factor j)
    (ids : bankSize n factor ≤ 2^v) :
    let j := bankSize n factor
    let p := scanCompleted get count j 0 (zero v) 0
    val p.result=(selectedIndex n factor hf (val count)).val ∧ p.gates=j*(6*w+4*v) := by
  let i := selectedIndex n factor hf (val count)
  obtain ⟨t,sel,lo,hi,_⟩ := chosen_spec factor hf _ nonempty
  have mono : StrictMono (lengthAt factor) := strictMono_nat_of_lt_succ (fun k=>(grows factor hf k).2)
  have eq : i.val=t := mono.injective ((index_correct n factor hf _ nonempty bound).trans sel)
  have law (j : ℕ) (hj : j<bankSize n factor) :
      val (get j)≤val count ↔ j ≤ i.val := by
    rw [valid j hj,eq]
    constructor
    · intro ok
      by_contra! later
      exact (not_lt_of_ge ok) (hi.trans_le (mono.monotone (by omega)))
    · intro le
      exact (mono.monotone le).trans lo
  obtain ⟨out,work⟩ := scan_completed get count (bankSize n factor) 0 i.val (zero v) 0
    (by simpa using ids) (fun j _ hj=>law j (by simpa using hj))
  have pos : 0 < bankSize n factor := Nat.zero_lt_succ _
  have last : i.val ≤ bankSize n factor-1 := by have h:=i.isLt; omega
  simpa [pos, Nat.min_eq_left last, i] using And.intro out work

end MatchingPTAS.UnknownLength
