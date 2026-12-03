import MatchingPTAS.ResourceSerialArchive
import MatchingPTAS.ResourceSerialCoins
import MatchingPTAS.ResourceQuotaMachine

/-! Bit-level control for a physical schedule: a zero quota still enters
its window, and the last record in a quota enters all empty successors. -/
namespace MatchingPTAS.Resources.Serial
variable {J : Type}

def decCount (w a : ℕ) : WithGates (Option ℕ) :=
  let x:=fromNat w a
  let q:=difference x (fromNat w 1)
  if q.result.2 then ⟨some (val q.result.1),q.gates⟩ else ⟨none,q.gates⟩

theorem dec_count {w a : ℕ} (pos : 0<w) (fit : a<2^w) :
    (decCount w a).result=(if 0<a then some (a-1) else none) ∧ (decCount w a).gates=6*w := by
  have one : 1<2^w:=(show 1<2^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) pos)
  obtain ⟨test,sub,cost⟩:=difference_spec (fromNat w a) (fromNat w 1)
  rw [fromNat_val w a fit,fromNat_val w 1 one] at test sub
  by_cases hi : 0<a
  · have ok:=test.mpr hi
    simp [decCount,ok,sub ok,cost,hi]
  · have no:=Bool.eq_false_iff.mpr (fun h=>hi (test.mp h))
    simp [decCount,no,cost,hi]

def normalizeClock (w : ℕ) : List (J×ℕ) → WithGates (List J×ClockPC J)
  | []=>⟨([],⟨none,[]⟩),0⟩
  | (j,q)::qs=>
    let t:=decCount w q
    match t.result with
    | some rem=>⟨([j],⟨some (j,rem),qs⟩),t.gates⟩
    | none=>let rest:=normalizeClock w qs;⟨(j::rest.result.1,rest.result.2),t.gates+rest.gates⟩

theorem normalize_clock (w : ℕ) (pos : 0<w) (qs : List (J×ℕ)) (fit : ∀z∈qs,z.2<2^w) :
    (normalizeClock w qs).result=advance qs ∧ (normalizeClock w qs).gates=(advance qs).1.length*(6*w) := by
  induction qs with
  | nil=>simp [normalizeClock,advance]
  | cons z zs ih=>
    obtain ⟨j,q⟩:=z
    obtain ⟨eq,bill⟩:=dec_count pos (fit (j,q) List.mem_cons_self)
    obtain ⟨rest,paid⟩:=ih (fun z hz=>fit _ (List.mem_cons_of_mem _ hz))
    cases q with
    | zero=>simp [normalizeClock,advance,eq,bill,rest,paid,Nat.succ_mul]; ring
    | succ q=>simp [normalizeClock,advance,eq,bill]

def oneClock (w : ℕ) (pc : ClockPC J) : WithGates (List J×ClockPC J) :=
  match pc.current with
  | none=>⟨([],pc),0⟩
  | some (j,q)=>let t:=decCount w q
    match t.result with
    | some rem=>⟨([],⟨some (j,rem),pc.tail⟩),t.gates⟩
    | none=>let rest:=normalizeClock w pc.tail;⟨rest.result,t.gates+rest.gates⟩

theorem one_clock (w : ℕ) (pos : 0<w) (pc : ClockPC J)
    (live : ∀z∈pc.current,z.2<2^w) (saved : ∀z∈pc.tail,z.2<2^w) :
    (oneClock w pc).result=afterOne pc ∧ (oneClock w pc).gates≤(1+(afterOne pc).1.length)*(6*w) := by
  obtain ⟨s,qs⟩:=pc
  cases s with
  | none=>simp [oneClock,afterOne]
  | some z=>
    obtain ⟨j,q⟩:=z
    obtain ⟨eq,cost⟩:=dec_count pos (live (j,q) (by simp))
    obtain ⟨future,paid⟩:=normalize_clock w pos qs saved
    cases q with
    | zero=>simp [oneClock,afterOne,eq,cost,future,paid,Nat.add_mul]
    | succ q=>simp [oneClock,afterOne,eq,cost]

/-- The binomial quota tally uses one fixed-width adder per incoming coin
response, even when that response came from the deterministic fallback. -/
theorem quota_tally (w a : ℕ) (b : Bool) (size : a+bit b<2^w) :
    val (plus (fromNat w a) (zero w) b).result.1=a+bit b ∧
      (plus (fromNat w a) (zero w) b).gates=5*w := by
  have sum:=plus_value (fromNat w a) (zero w) b
  rw [val_zero,fromNat_val w a (by omega)] at sum
  refine ⟨?_,plus_gates ..⟩
  cases q:(plus (fromNat w a) (zero w) b).result.2 <;> simp only [q,bit,ite_false,ite_true,mul_zero,mul_one,add_zero,Bool.false_eq_true] at sum size ⊢ <;> omega

end MatchingPTAS.Resources.Serial
