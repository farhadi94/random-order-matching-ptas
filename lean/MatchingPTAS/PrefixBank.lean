import MatchingPTAS.PrefixWrapper

/-! A simultaneous finite family of one-pass copies. Each copy stops reading
at its own horizon, the count uses one counter, and the optional input
buffer never holds more than its quota. -/
namespace MatchingPTAS.UnknownLength
variable {n : ℕ}

noncomputable def drawFamily : {k : ℕ} → (B : Fin k → Type) → (∀ i, PMF (B i)) → PMF (∀ i, B i)
  | 0, _, _ => PMF.pure (fun i => Fin.elim0 i)
  | k+1, B, p => (p 0).bind (fun x => (drawFamily (fun i : Fin k => B i.succ)
      (fun i => p i.succ)).map (fun xs => Fin.cons x xs))

theorem draw_coordinate {k : ℕ} (B : Fin k → Type) (p : ∀ i, PMF (B i)) (i : Fin k)
    {γ : Type} (f : B i → PMF γ) : (drawFamily B p).bind (fun x => f (x i)) = (p i).bind f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [drawFamily,PMF.bind_bind,PMF.bind_map,Function.comp_def,Fin.cons_zero,PMF.bind_const]
    | succ i =>
      simp only [drawFamily,PMF.bind_bind,PMF.bind_map,Function.comp_def,Fin.cons_succ]
      simp only [ih (fun j : Fin k => B j.succ) (fun j => p j.succ) i f,PMF.bind_const]

structure BankState {d : ℕ} (A : Fin d → OnePass n) where
  count : ℕ
  buf : List (Record n)
  branch : ∀ i, (A i).State

noncomputable def bankStart {d : ℕ} (A : Fin d → OnePass n) : PMF (BankState A) :=
  (drawFamily (fun i => (A i).State) (fun i => (A i).start)).map (fun x => ⟨0,[],x⟩)

def bufferNext (cap count : ℕ) (buf : List (Record n)) (e : Record n) :=
  if count < cap then buf++[e] else buf

noncomputable def bankStep {d : ℕ} (A : Fin d → OnePass n) (horizon : Fin d → ℕ)
    (cap : ℕ) (s : BankState A) (e : Record n) : PMF (BankState A) :=
  (drawFamily (fun i => (A i).State) (fun i => if s.count < horizon i then (A i).step (s.branch i) e
    else PMF.pure (s.branch i))).map (fun x => ⟨s.count+1,bufferNext cap s.count s.buf e,x⟩)

noncomputable def bankRead {d : ℕ} (A : Fin d → OnePass n) (horizon : Fin d → ℕ) (cap : ℕ)
    (q : List (Record n)) : PMF (BankState A) :=
  q.foldl (fun p e => p.bind (fun s => bankStep A horizon cap s e)) (bankStart A)

theorem bank_append {d : ℕ} (A : Fin d → OnePass n) (horizon : Fin d → ℕ) (cap : ℕ)
    (q : List (Record n)) (e : Record n) :
    bankRead A horizon cap (q++[e])=(bankRead A horizon cap q).bind (fun s => bankStep A horizon cap s e) := by
  simp [bankRead,List.foldl_append]

theorem buffer_prefix (cap : ℕ) (q : List (Record n)) (e : Record n) :
    bufferNext cap q.length (q.take cap) e=(q++[e]).take cap := by
  unfold bufferNext
  by_cases h : q.length < cap
  · rw [if_pos h,List.take_of_length_le h.le,List.take_of_length_le (by simp; omega)]
  · rw [if_neg h,List.take_append_of_le_length (le_of_not_gt h)]

/-- Exact marginal of every horizon copy jointly with the deterministic
count and capped buffer, against any final randomized observation. -/
theorem bank_coordinate {d : ℕ} (A : Fin d → OnePass n) (horizon : Fin d → ℕ) (cap : ℕ)
    (q : List (Record n)) (i : Fin d) {γ : Type}
    (f : ℕ → List (Record n) → (A i).State → PMF γ) :
    (bankRead A horizon cap q).bind (fun s => f s.count s.buf (s.branch i)) =
      ((A i).read (A i).start (q.take (horizon i))).bind (f q.length (q.take cap)) := by
  induction q using List.reverseRecOn generalizing f with
  | nil =>
    change ((drawFamily (fun j => (A j).State) (fun j => (A j).start)).map
      (fun x => (⟨0,[],x⟩:BankState A))).bind _ = _
    rw [PMF.bind_map]
    simpa only [Function.comp_def,List.take_nil,List.length_nil,OnePass.read,List.foldl_nil] using
      draw_coordinate (fun j => (A j).State) (fun j => (A j).start) i (f 0 [])
  | append_singleton q e ih =>
    rw [bank_append,PMF.bind_bind]
    let observe (k : ℕ) (buf : List (Record n)) (a : (A i).State) :=
      (if k < horizon i then (A i).step a e else PMF.pure a).bind
        (f (k+1) (bufferNext cap k buf e))
    have hh (s : BankState A) : (bankStep A horizon cap s e).bind (fun t => f t.count t.buf (t.branch i)) =
        observe s.count s.buf (s.branch i) := by
      unfold bankStep
      rw [PMF.bind_map]
      exact draw_coordinate (fun j => (A j).State)
        (fun j => if s.count<horizon j then (A j).step (s.branch j) e else PMF.pure (s.branch j))
        i (f (s.count+1) (bufferNext cap s.count s.buf e))
    simp_rw [hh]
    rw [ih observe]
    dsimp only [observe]
    rw [buffer_prefix]
    by_cases h : q.length < horizon i
    · simp only [if_pos h]
      rw [List.take_of_length_le h.le,List.take_of_length_le (show (q++[e]).length ≤ horizon i by simp; omega)]
      rw [OnePass.read_append]
      simp only [OnePass.read,List.foldl_cons,List.foldl_nil,PMF.bind_bind,List.length_append,List.length_cons,List.length_nil,zero_add]
    · simp only [if_neg h]
      rw [List.take_append_of_le_length (le_of_not_gt h)]
      simp only [PMF.pure_bind,List.length_append,List.length_cons,List.length_nil,zero_add]

end MatchingPTAS.UnknownLength
