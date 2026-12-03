import MatchingPTAS.SamplingSuffixPredicate
import MatchingPTAS.SamplingPatternGeometry

/-! # Driving the finite training procedure on original arrivals

A stage reads its sampled reference subgraph, then folds each of the two
candidate intervals into vertex arrays. The candidate lists specify the
read-only input order. They are never copied into the state.
-/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer LocalPatterns Concentration
variable {n : ℕ}

structure Batch (n : ℕ) where
  reference : Finset (Edge n)
  second : List (Edge n)
  third : List (Edge n)

structure Config (n : ℕ) where
  radius : ℕ
  support : ℕ
  score : Fin n → Finset (Edge n) → ℚ
  referenceRate : ℕ → ℚ
  candidateRate : ℕ → ℚ
  size : ℕ → ℚ
  degreeLimit : ℕ → ℚ

structure State (n : ℕ) where
  total : Vector ℚ n
  stamp : Vector ℕ n
  byLoad : Vector Bool n

def initial (n : ℕ) : State n := ⟨Vector.replicate n 0,Vector.replicate n 0,Vector.replicate n false⟩

def onlineContribution (T : Finset (Fin n)) (w : Fin n → ℚ) (e : Edge n) (v : Fin n) : ℚ :=
  if e.lo ∈ T ∧ e.hi ∈ T then (if e.lo=v then w e.hi else if e.hi=v then w e.lo else 0) else 0

/-- A single current edge changes at most two array positions. -/
def update (T : Finset (Fin n)) (w : Fin n → ℚ) (s : Vector ℚ n) (e : Edge n) : Vector ℚ n :=
  if e.lo ∈ T ∧ e.hi ∈ T then
    (s.set e.lo.val (s[e.lo.val]+w e.hi)).set e.hi.val (s[e.hi.val]+w e.lo)
  else s

theorem update_at (T : Finset (Fin n)) (w : Fin n → ℚ) (s : Vector ℚ n) (e : Edge n) (v : Fin n) :
    (update T w s e)[v.val] = s[v.val]+onlineContribution T w e v := by
  by_cases hv : e.lo ∈ T ∧ e.hi ∈ T
  · simp only [update,onlineContribution,if_pos hv,Vector.getElem_set,Fin.val_inj]
    by_cases hl : e.lo=v <;> by_cases hh : e.hi=v
    · exact False.elim ((ne_of_lt e.lt) (hl.trans hh.symm))
    all_goals simp_all
  · simp [update,onlineContribution,hv]

/-- Exact sum on each physical input interval. -/
theorem fold_at (T : Finset (Fin n)) (w : Fin n → ℚ) (xs : List (Edge n)) (s : Vector ℚ n)
    (v : Fin n) (simple : xs.Nodup) :
    (xs.foldl (update T w) s)[v.val] = s[v.val]+∑ e ∈ xs.toFinset, onlineContribution T w e v := by
  induction xs generalizing s with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨he,ht⟩ := List.nodup_cons.mp simple
    rw [List.foldl_cons,ih _ ht,update_at,List.toFinset_cons,Finset.sum_insert (by simpa using he)]; ring

def active (s : State n) (i : ℕ) := univ.filter (fun v : Fin n => s.stamp[v.val]=i)

def refEstimate (cfg : Config n) (i : ℕ) (H : Finset (Edge n)) (v : Fin n) : ℚ :=
  (∑ Q ∈ smallSupports (view H v cfg.radius) cfg.support, coeff (cfg.score v) Q/(cfg.referenceRate i)^Q.card)/(cfg.candidateRate i)

def balances (cfg : Config n) (i : ℕ) (s : State n) (b : Batch n) :=
  b.second.foldl (update (active s i) (fun v => cfg.size i*refEstimate cfg i b.reference v)) s.total

def postLoad (cfg : Config n) (i : ℕ) (s : State n) (b : Batch n) :=
  (active s i).filter (fun v => (balances cfg i s b)[v.val] < 1)

def keepActive (cfg : Config n) (i : ℕ) (s : State n) (b : Batch n) : Finset (Fin n) :=
  let T := postLoad cfg i s b
  let deg := b.third.foldl (update T (fun _ => 1)) (Vector.replicate n 0)
  T.filter (fun v => deg[v.val] ≤ cfg.degreeLimit i)

/-- The stamp of a surviving vertex increments; a departed vertex keeps its last
active index and its recorded trigger forever. -/
def step (cfg : Config n) (i : ℕ) (s : State n) (b : Batch n) : State n :=
  let live := active s i
  let total := balances cfg i s b
  let post := live.filter (fun v => total[v.val] < 1)
  let degree := b.third.foldl (update post (fun _ => 1)) (Vector.replicate n 0)
  let passed := post.filter (fun v => degree[v.val] ≤ cfg.degreeLimit i)
  ⟨total,
    Vector.ofFn (fun v => if v ∈ passed then i+1 else s.stamp[v.val]),
    Vector.ofFn (fun v => if v ∈ live then decide (1 ≤ total[v.val]) else s.byLoad[v.val])⟩

def run (cfg : Config n) (b : ℕ → Batch n) : ℕ → State n
  | 0 => initial n
  | i+1 => step cfg i (run cfg b i) (b i)

def exit (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (v : Fin n) := (run cfg b N).stamp[v.val]

private theorem pass_active (cfg : Config n) (i : ℕ) (s : State n) (b : Batch n) :
    keepActive cfg i s b ⊆ active s i := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem next_stamp (cfg : Config n) (b : ℕ → Batch n) (i : ℕ) (v : Fin n) :
    exit cfg b (i+1) v = if v ∈ keepActive cfg i (run cfg b i) (b i) then i+1 else exit cfg b i v := by
  simp only [exit,run,step,Vector.getElem_ofFn] <;> rfl

theorem exit_le (cfg : Config n) (b : ℕ → Batch n) (i : ℕ) (v : Fin n) : exit cfg b i v ≤ i := by
  induction i with
  | zero => simp [exit,run,initial]
  | succ i ih => rw [next_stamp]; split <;> omega

private theorem stamp_mono (cfg : Config n) (b : ℕ → Batch n) (v : Fin n) : Monotone (fun i => exit cfg b i v) := by
  apply monotone_nat_of_le_succ; intro i; have := exit_le cfg b i v; rw [next_stamp]; split <;> omega

theorem earlier_stamp_fixed (cfg : Config n) (b : ℕ → Batch n) (i N : ℕ) (hi : i ≤ N) (v : Fin n)
    (old : exit cfg b i v < i) : exit cfg b N v = exit cfg b i v := by
  induction N,hi using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [next_stamp]
    have no : v ∉ keepActive cfg j (run cfg b j) (b j) := by
      intro h; have H := (mem_filter.mp (pass_active cfg j _ _ h)).2
      change exit cfg b j v=j at H; omega
    rw [if_neg no,ih]

/-- The public final stamps recover every historical active set exactly. -/
theorem active_at (cfg : Config n) (b : ℕ → Batch n) (i N : ℕ) (hi : i ≤ N) :
    active (run cfg b i) i = activeVertices (exit cfg b N) i := by
  ext v; simp only [active,activeVertices,mem_filter,mem_univ,true_and]
  change exit cfg b i v=i ↔ i ≤ exit cfg b N v
  constructor
  · intro h; simpa only [h] using stamp_mono cfg b v hi
  · intro h; by_contra hn
    have hh : exit cfg b i v < i := by have := exit_le cfg b i v; omega
    rw [earlier_stamp_fixed cfg b i N hi v hh] at h; omega

end MatchingPTAS.SamplingDriver
