import MatchingPTAS.WeightBankEncoding
import MatchingPTAS.PrefixBankEncoding
import MatchingPTAS.WeightOperationalBuffer
import MatchingPTAS.WeightBlockMachine

/-! The unknown-length prefix bank runs on the actual filtered, rounded
records of a live weight class. Its bit bound transfers to the outer bank. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open WeightSparseBank Resources UnknownLength Finset

private theorem rounded_row (hb : 1<b) (k : Key b) (x : Record n) (hx : k∈hits b x) :
    recordBound (b^b) (reweight b k.1 k.2 x) := by
  let G : GraphInput n := ⟨{x.edge},fun _ => x.weight,fun _ _ => x.positive⟩
  have he : x.edge ∈ (input G b k.1 k.2).edges := mem_filter.mpr ⟨by simp [G],(mem_hits x k).mp hx⟩
  have small : units b k.1 k.2 x.weight<b^b := (integer_bounds G hb _ _ _ he).2.1
  have large : 1<2^(b^b) := Nat.one_lt_two_pow (by positivity)
  simpa [recordBound,Fits,reweight] using And.intro (small.trans (b^b).lt_two_pow_self) large

theorem key_read_actual (A : Labeled n) (k : Key b) (q : List (Record n)) :
    readKey (rules n b) A.core.start (step A) k q=A.core.read A.core.start
      ((q.filter (fun x => decide (k∈hits b x))).map (reweight b k.1 k.2)) := by
  unfold readKey OnePass.read
  rw [List.foldl_map];rfl

private theorem routed_prefix (A : Fin d → Labeled n) (N : Fin d → ℕ) (pick : ℕ → Fin d)
    (cap L W B m : ℕ) (hb : 1<b) (k : Key b) :
    let P := polyBank A N pick cap L W
    ∀s : ReachKey P.core.start (step (b:=b) P) B m k,
      ∃q : List (Record n),q.length≤m ∧ (∀x∈q,recordBound (b^b) x) ∧
        s.val∈(bankRead (fun i => (A i).core) N cap q).support := by
  intro P s
  obtain ⟨q,len,_,hq⟩ := s.property
  rw [key_read_actual] at hq
  let keep := q.filter (fun x => decide (k∈hits b x))
  refine ⟨keep.map (reweight b k.1 k.2),by simpa using (List.length_filter_le ..).trans len,?_,hq⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact rounded_row hb k y (of_decide_eq_true (List.mem_filter.mp hy).2)

/-- The only input encodings required are those of individual known-length
copies on bounded integer records. Both kinds of simultaneous copies are
included in the width. -/
theorem weighted_prefix_encoding (A : Fin d → Labeled n) (N : Fin d → ℕ) (pick : ℕ → Fin d)
    (cap L W B m v q w : ℕ) (hn : 0<n) (hb : 1<b) (ids : n≤2^v) (clock : m<2^q)
    (copies : ∀i,BranchReach (fun j => (A j).core) (b^b) m i ↪ Fin (2^w)) :
    let P := polyBank A N pick cap L W
    let inner := (q+(1+((v+v)+((b^b)+(b^b))+1)*cap))+w*d
    Nonempty (ReachBank P.core.start (step (b:=b) P) B m ↪ Fin (2^((1+((B+1)+(B+1)))+
      (((b+(B+B+b))+inner)+1)*(b*(b+Nat.log b n+1))))) := by
  intro P inner
  obtain ⟨fmt⟩ := prefix_bank_encoding (N:=N) (cap:=cap) ids clock copies
  apply sparse_bank_encoding hn hb
  intro k
  let castState (s : ReachKey P.core.start (step (b:=b) P) B m k) :
      PrefixReach (fun i => (A i).core) N cap (b^b) m :=
    ⟨s.val,routed_prefix A N pick cap L W B m hb k s⟩
  refine ⟨fun s => fmt (castState s),?_⟩
  intro x y eq
  have branches := congrArg (fun t : PrefixReach (fun i => (A i).core) N cap (b^b) m => t.val) (fmt.injective eq)
  exact Subtype.ext branches

end MatchingPTAS.WeightBlocks
