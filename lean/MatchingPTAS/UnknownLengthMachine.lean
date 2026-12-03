import MatchingPTAS.UnknownLength
import MatchingPTAS.PrefixBank

/-! Realizing the EOF rule as a single one-pass machine with a counter,
capped buffer, and logarithmically many predetermined horizon copies. -/
namespace MatchingPTAS.UnknownLength
open Finset LengthGrid
variable {n : ℕ}

private theorem bind_support {α γ : Type} (p : PMF α) (f h : α → PMF γ)
    (eq : ∀ x ∈ p.support, f x=h x) : p.bind f=p.bind h := by
  ext y
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [eq x hx]
  · rw [(p.apply_eq_zero_iff x).mpr hx,zero_mul,zero_mul]

theorem bank_shape {d : ℕ} (A : Fin d → OnePass n) (horizon : Fin d → ℕ) (cap : ℕ)
    (q : List (Record n)) :
    ∀ s ∈ (bankRead A horizon cap q).support, s.count=q.length ∧ s.buf=q.take cap := by
  induction q using List.reverseRecOn with
  | nil =>
    intro s hs
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact ⟨rfl,by simp⟩
  | append_singleton q e ih =>
    intro s hs
    rw [bank_append] at hs
    obtain ⟨b,hb,hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    obtain ⟨hc,he⟩ := ih b hb
    change b.count+1=(q++[e]).length ∧ bufferNext cap b.count b.buf e=(q++[e]).take cap
    exact ⟨by simp [hc],by rw [hc,he,buffer_prefix]⟩

noncomputable def bankMachine {d : ℕ} (A : Fin d → OnePass n)
    (horizon : Fin d → ℕ) (pick : ℕ → Fin d) (cap : ℕ) : OnePass n where
  State := BankState A
  start := bankStart A
  step := bankStep A horizon cap
  finish := fun s => if s.count ≤ cap then PMF.pure (fromBuffer s.buf)
    else (A (pick s.count)).finish (s.branch (pick s.count))

theorem bank_law {d : ℕ} (A : Fin d → OnePass n) (horizon : Fin d → ℕ)
    (pick : ℕ → Fin d) (cap : ℕ) (q : List (Record n)) :
    kernel (bankMachine A horizon pick cap) q =
      if q.length ≤ cap then PMF.pure (fromBuffer q)
      else kernel (A (pick q.length)) (q.take (horizon (pick q.length))) := by
  let i := pick q.length
  let f (k : ℕ) (buf : List (Record n)) (x : (A i).State) :=
    if k ≤ cap then PMF.pure (fromBuffer buf) else (A i).finish x
  have h := bank_coordinate A horizon cap q i f
  have changeFinish : kernel (bankMachine A horizon pick cap) q =
      (bankRead A horizon cap q).bind (fun s => f s.count s.buf (s.branch i)) := by
    apply bind_support (bankRead A horizon cap q)
    intro s hs
    have eq := (bank_shape A horizon cap q s hs).1
    change (if s.count ≤ cap then PMF.pure (fromBuffer s.buf)
      else (A (pick s.count)).finish (s.branch (pick s.count)))=_
    dsimp only [i,f]
    rw [eq]
  rw [changeFinish,h]
  by_cases small : q.length ≤ cap
  · simp [f,small,List.take_of_length_le small,PMF.bind_const]
  · simp [f,i,small,kernel]

noncomputable def bankSize (n : ℕ) (factor : ℝ) : ℕ :=
  ⌈Real.log (max 1 (n*n):ℕ)/Real.log factor⌉₊+1

noncomputable def pickIndex (factor : ℝ) (hf : 1 < factor) (m : ℕ) : ℕ :=
  if hm : 0 < m then (completed_prefix factor hf m hm).choose else 0

noncomputable def selectedIndex (n : ℕ) (factor : ℝ) (hf : 1 < factor) (m : ℕ) : Fin (bankSize n factor) :=
  if h : pickIndex factor hf m < bankSize n factor then ⟨_,h⟩ else ⟨0,Nat.zero_lt_succ _⟩

theorem index_correct (n : ℕ) (factor : ℝ) (hf : 1 < factor) (m : ℕ) (hm : 0 < m) (hcap : m ≤ n*n) :
    lengthAt factor (selectedIndex n factor hf m).val = chosen factor hf m := by
  let i := (completed_prefix factor hf m hm).choose
  have lo := (completed_prefix factor hf m hm).choose_spec.1
  have bound := index_bound factor hf i (max 1 (n*n)) (lo.trans (hcap.trans (le_max_right _ _)))
  have hi : i < bankSize n factor := Nat.lt_succ_of_le (Nat.cast_le.mp
    (bound.trans (Nat.le_ceil (Real.log (max 1 (n*n):ℕ)/Real.log factor))))
  simp only [selectedIndex,pickIndex,dif_pos hm,chosen]
  rw [dif_pos hi]

theorem edge_count_cap (G : GraphInput n) : G.edges.card ≤ n*n := by
  have h := Fintype.card_le_of_injective (fun e : Edge n => (e.lo,e.hi)) (by
    intro e f eq; exact Edge.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  exact (card_le_card (subset_univ G.edges)).trans (by simpa using h)

noncomputable def machine (n : ℕ) (factor : ℝ) (hf : 1 < factor) (cap : ℕ) (A : ℕ → OnePass n) : OnePass n :=
  let horizon := fun i : Fin (bankSize n factor) => lengthAt factor i.val
  bankMachine (fun i => A (horizon i)) horizon (selectedIndex n factor hf) cap

theorem machine_law (G : GraphInput n) (factor : ℝ) (hf : 1 < factor) (cap : ℕ)
    (A : ℕ → OnePass n) (q : List (Record n)) (hq : q ∈ G.orders) :
    kernel (machine n factor hf cap A) q=eofKernel factor hf cap A q := by
  unfold machine
  rw [bank_law]
  unfold eofKernel
  by_cases small : q.length ≤ cap
  · simp [small]
  · have hp : 0 < q.length := Nat.zero_lt_of_lt (lt_of_not_ge small)
    have len := (PrefixOrders.order_length (S:=G.records) hq).trans (records_card G)
    simp only [if_neg small,index_correct n factor hf _ hp (len ▸ edge_count_cap G)]

end MatchingPTAS.UnknownLength
