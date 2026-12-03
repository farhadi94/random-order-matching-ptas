import MatchingPTAS.ResourceBankStorage
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Previously trained suffix rules remain active on every future arrival

For a single physical edge, sample frozen bits in rule order. Later rules
can test its previously generated bits. The same realized vector is reused
by the active training call, physical buffer writes, and old-reference replay.
-/
namespace MatchingPTAS.Resources
variable {n k cap : ℕ}

structure Departure (n : ℕ) where
  stages : ℕ
  stamp : Vector ℕ n

/-- sumRate j k is the sum of the first k prescribed stage increments. -/
def suffixChance (sumRate : ℕ→ℚ) (rule : Departure n) (e : Edge n) : ℚ :=
  let a:=rule.stamp[e.lo.val]
  let b:=rule.stamp[e.hi.val]
  if rule.stages≤a ∧ rule.stages≤b then 1 else min 1 (sumRate (min rule.stages (min a b+1)))

def clippedChance (x : ℚ) := min 1 (max 0 x)

set_option linter.deprecated false in
noncomputable def coin (p : ℚ) : PMF Bool :=
  let q : NNReal := ⟨(clippedChance p:ℝ),by exact_mod_cast le_min (by norm_num : (0:ℚ)≤1) (le_max_left 0 p)⟩
  PMF.bernoulli q (by apply NNReal.coe_le_coe.mp;change (clippedChance p:ℝ)≤1;exact_mod_cast min_le_left (1:ℚ) (max 0 p))

def bitRead (bits : Vector Bool k) (j : Fin k) := bits[j.val]

def knownTags (b : Vector (Box (Record n) cap) k) (r : Record n) : Vector Bool k :=
  Vector.ofFn (fun j : Fin k=>decide (r∈b[j.val].rows))

def sourceRows (b : Vector (Box (Record n) cap) k) : List (Record n) :=
  (retained (fun j : Fin k=>b[j.val])).eraseDups

theorem sourceRows_iff (b : Vector (Box (Record n) cap) k) (r : Record n) :
    r∈sourceRows b ↔ ∃j : Fin k, r∈b[j.val].rows := by
  simp [sourceRows,retained]

def saveVotes (b : Vector (Box (Record n) cap) k) (bits : Vector Bool k) (r : Record n) :
    Vector (Box (Record n) cap) k :=
  Vector.ofFn (fun j : Fin k=>if bits[j.val] then b[j.val].offer r else b[j.val])

theorem saveVotes_rows (b : Vector (Box (Record n) cap) k) (bits : Vector Bool k) (r x : Record n) (j : Fin k)
    (hit : x∈(saveVotes b bits r)[j.val].rows) : x=r ∨ x∈b[j.val].rows := by
  simp only [saveVotes,Vector.getElem_ofFn] at hit
  split at hit
  · exact Box.offer_source _ _ _ hit
  · exact .inr hit

/-- Independent fresh coin for a recognized, frozen rule. Status none means
that the rule is untrained, so it cannot vote before its own freeze point. -/
noncomputable def voteOne (permit : Fin k→Vector Bool k→Record n→Bool)
    (sumRate : Fin k→ℕ→ℚ) (rules : Vector (Option (Departure n)) k) (x : Record n)
    (bits : Vector Bool k) (j : Fin k) : PMF (Vector Bool k) :=
  match rules[j.val] with
  | none => PMF.pure bits
  | some f => if permit j bits x then (coin (suffixChance (sumRate j) f x.edge)).map
        (fun v=>bits.set j.val v) else PMF.pure bits

noncomputable def voteSet (permit : Fin k→Vector Bool k→Record n→Bool)
    (sumRate : Fin k→ℕ→ℚ) (rules : Vector (Option (Departure n)) k) (x : Record n) : PMF (Vector Bool k) :=
  (List.finRange k).foldl (fun p j=>p.bind (fun bits=>voteOne permit sumRate rules x bits j))
    (PMF.pure (Vector.replicate k false))

/-- Uniformly thin the finite list of *already stored* records of the
reference. The independent coin for a not-yet-seen reference record is
provided by membership in the subsequent physical interval. -/
noncomputable def replayCoins (p : ℚ) (xs : List (Record n)) : PMF (List (Record n)) :=
  xs.foldl (fun prior x=>prior.bind (fun kept=>(coin p).map (fun yes=>if yes then x::kept else kept))) (PMF.pure [])

def killedBy (markers : List (Record n)) : Finset (Fin n) :=
  (markers.map Record.edge).toFinset.biUnion (fun e=>{e.lo,e.hi})

theorem killedBy_iff (xs : List (Record n)) (v : Fin n) :
    v∈killedBy xs ↔ ∃x∈xs,x.edge.Incident v := by
  simp [killedBy,Edge.Incident]

end MatchingPTAS.Resources
