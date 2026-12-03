import MatchingPTAS.TrainingIncrement
import MatchingPTAS.TrainingDigits
import MatchingPTAS.ThirdWindow

/-! First failure along successive physical updates. A successful degree
test supplies the graph-size and high-degree invariant for the *next*
stage, even though the next active set depends on the current samples. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LocalPatterns Concentration LoadTransfer ClockHistory
open scoped Classical

structure TrainingTest (n m : ℕ) where
  cfg : Config n
  original : Finset (Edge n)
  reference : Finset (Edge n)
  code : Edge n ↪ Fin m
  digits : ℕ → ℕ
  N : ℕ → ℕ
  scale : ℕ → ℝ
  tolerance : ℕ → ℝ
  cost : ℕ → ℝ
  exponent : ℕ
  rank : ℝ
  score : Fin n → ℝ
  weight : Fin n → ℝ

namespace TrainingTest
variable (X : TrainingTest n m)

def liveGraph (i : ℕ) (u : Cursor n) := internalEdges u.unread.toFinset (active u.arrays i)

structure Admissible (i : ℕ) (u : Cursor n) : Prop where
  simple : u.unread.Nodup
  original : u.unread.toFinset ⊆ X.original
  distinct : Disjoint X.reference u.unread.toFinset
  stamp : ∀ v : Fin n,u.arrays.stamp[v.val] ≤ i
  budget : GraphBudget (liveGraph i u) X.weight (X.N i) X.exponent X.rank

def sampleFault (i : ℕ) (u : Cursor n) (p : Fin m → Option Bool) : Prop :=
  let B := clockBatch X.reference u.unread X.code p (fun _ => none)
  X.cost i ≤ ∑ v,X.weight v*(if incrementError X.cfg i u.arrays (liveGraph i u) X.score B (X.tolerance i) v then 1 else 0)

def successor (i : ℕ) (u : Cursor n) (p q : Fin m → Option Bool) :=
  advance X.cfg X.reference X.code i p q u

def thirdFault (i : ℕ) (u : Cursor n) (p q : Fin m → Option Bool) : Prop :=
  let v := X.successor i u p q
  let B := clockBatch X.reference u.unread X.code p q
  let J := internalEdges (beforeThird u.unread X.code p).toFinset (postLoad X.cfg i u.arrays B)
  let counts := internalEdges B.third.toFinset (postLoad X.cfg i u.arrays B)
  ¬ GraphBudget (liveGraph (i+1) v) X.weight (X.N (i+1)) X.exponent X.rank ∨
    X.rank/(X.N i:ℝ)^X.exponent ≤ (((lowVertices J (X.scale i)).filter
      (fun w => (X.cfg.degreeLimit i:ℝ)<((incident counts w).card:ℝ))).card:ℝ)

theorem successful_next {i : ℕ} {u : Cursor n} (valid : X.Admissible i u) (p q : Fin m → Option Bool)
    (pass : ¬X.thirdFault i u p q) : X.Admissible (i+1) (X.successor i u p q) := by
  have sub : (X.successor i u p q).unread.toFinset ⊆ u.unread.toFinset := by
    intro f hf
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hf)).1).1
  refine ⟨(valid.simple.filter _).filter _,sub.trans valid.original,valid.distinct.mono_right sub,?_,?_⟩
  · intro w
    simp only [successor,advance,step,Vector.getElem_ofFn]
    split
    · exact le_rfl
    · exact (valid.stamp w).trans (Nat.le_succ _)
  · by_contra h
    exact pass (Or.inl h)

def risk : ℕ → ℕ → Cursor n → ℝ
  | 0,_,_ => 0
  | l+1,i,u => digitMean m (X.digits i) fun w =>
      let p := fun e => pairMark (w e)
      if X.sampleFault i u p then 1 else digitMean m (X.digits i) fun z =>
        let q := fun e => degreeMark (z e)
        if X.thirdFault i u p q then 1 else risk l (i+1) (X.successor i u p q)

theorem adaptive_risk (S : ℕ) (ep ed : ℝ) (hp : 0≤ep) (hd : 0≤ed)
    (digits : ∀ i<S,0<X.digits i)
    (first : ∀ i<S,∀ u,X.Admissible i u →
      digitMean m (X.digits i) (fun w => if X.sampleFault i u (fun e => pairMark (w e)) then 1 else 0) ≤ ep)
    (third : ∀ i<S,∀ u,X.Admissible i u → ∀ p,
      digitMean m (X.digits i) (fun z => if X.thirdFault i u p (fun e => degreeMark (z e)) then 1 else 0) ≤ ed) :
    ∀ l i, i+l≤S → ∀ u, X.Admissible i u → X.risk l i u ≤ (l:ℝ)*(ep+ed) := by
  intro l
  induction l with
  | zero => intro i h u valid; simp [risk]
  | succ l ih =>
    intro i inRange u valid
    have hi : i<S := by omega
    let t := X.digits i
    let B := (l:ℝ)*(ep+ed)
    have nonneg : 0≤B := by dsimp [B];positivity
    let bad := fun w : Fin m → Fin t => X.sampleFault i u (fun e => pairMark (w e))
    let q := fun (z : Fin m → Fin t) e => degreeMark (z e)
    have after (p) :
        digitMean m t (fun z => if X.thirdFault i u p (q z) then 1 else X.risk l (i+1) (X.successor i u p (q z))) ≤ ed+B := by
      have cross := digit_mono (m:=m) (t:=t) _ (fun z => (if X.thirdFault i u p (q z) then (1:ℝ) else 0)+B)
        (fun z => show (if X.thirdFault i u p (q z) then (1:ℝ) else X.risk l (i+1) (X.successor i u p (q z))) ≤ _ from by
          by_cases f : X.thirdFault i u p (q z)
          · simp [f,nonneg]
          · simpa [f] using ih (i+1) (by omega) _ (X.successful_next valid p (q z) f))
      rw [digit_add,digit_const (digits i hi)] at cross
      exact cross.trans (add_le_add (third i hi u valid p) (le_refl B))
    have rest : 0≤ed+B := add_nonneg hd nonneg
    have cross := digit_mono (m:=m) (t:=t) _ (fun w => (if bad w then (1:ℝ) else 0)+(ed+B))
      (fun w => show (if bad w then (1:ℝ) else digitMean m t (fun z =>
        if X.thirdFault i u (fun e => pairMark (w e)) (q z) then 1 else
        X.risk l (i+1) (X.successor i u (fun e => pairMark (w e)) (q z)))) ≤ _ from by
        by_cases f : bad w
        · simp [f,rest]
        · simpa [f] using after (fun e => pairMark (w e)))
    rw [digit_add,digit_const (digits i hi)] at cross
    have limit : X.risk (l+1) i u ≤ ep+(ed+B) :=
      cross.trans (add_le_add (first i hi u valid) (le_refl (ed+B)))
    exact limit.trans_eq (by dsimp [B];push_cast;ring)

end TrainingTest
end MatchingPTAS.SamplingDriver
