import MatchingPTAS.ResourceKernel
import MatchingPTAS.ResourceCoefficients
/-! # The actual coefficient is a bounded arithmetic formula
Leaves are Boolean answers, signs, or one of the first D+1 polynomial values.
Bounded formula size gives uniform width for every temporary coefficient,
including unreduced intermediate products and complete cancellation. -/
namespace MatchingPTAS.Resources
open LocalPatterns

inductive QFormula
  | lit (v : ℚ)
  | add (a b : QFormula)
  | mul (a b : QFormula)

namespace QFormula
def eval : QFormula→ℚ
  | .lit q=>q
  | .add x y=>x.eval+y.eval
  | .mul x y=>x.eval*y.eval

def nodes : QFormula→ℕ
  | .lit _=>1
  | .add x y | .mul x y=>x.nodes+y.nodes+1

def allLeaves (P : ℚ→Prop) : QFormula→Prop
  | .lit q=>P q
  | .add x y | .mul x y=>allLeaves P x ∧ allLeaves P y

def foldSum : List QFormula→QFormula
  | []=>.lit 0
  | e::es=>.add e (foldSum es)

def foldProd : List QFormula→QFormula
  | []=>.lit 1
  | e::es=>.mul e (foldProd es)

@[simp] theorem sum_eval (es : List QFormula) : (foldSum es).eval=(es.map eval).sum:=by
  induction es with | nil=>rfl | cons e es ih=>simp [foldSum,eval,ih]
@[simp] theorem prod_eval (es : List QFormula) : (foldProd es).eval=(es.map eval).prod:=by
  induction es with | nil=>rfl | cons e es ih=>simp [foldProd,eval,ih]

theorem fold_sizes (es : List QFormula) (H : ℕ) (size : ∀e∈es,e.nodes≤H) :
    (foldSum es).nodes≤1+es.length*(H+1) ∧ (foldProd es).nodes≤1+es.length*(H+1) := by
  induction es with
  | nil=>simp [foldSum,foldProd,nodes]
  | cons e es ih=>
    obtain ⟨s,p⟩:=ih (fun q h=>size q (List.mem_cons_of_mem _ h))
    have one:=size e (List.mem_cons_self ..)
    simp only [foldSum,foldProd,nodes,List.length_cons,Nat.add_mul,one_mul];omega

theorem fold_leaves (P : ℚ→Prop) (zero : P 0) (one : P 1) (es : List QFormula)
    (ok : ∀e∈es,e.allLeaves P) : (foldSum es).allLeaves P ∧ (foldProd es).allLeaves P:=by
  induction es with
  | nil=>exact ⟨zero,one⟩
  | cons e es ih=>
    obtain ⟨s,p⟩:=ih (fun q h=>ok q (List.mem_cons_of_mem _ h))
    exact ⟨⟨ok e (List.mem_cons_self ..),s⟩,⟨ok e (List.mem_cons_self ..),p⟩⟩

/-- Any finite enumeration gives the same formula value. In applications one
can enumerate masks in ascending index order. No algebraic summation oracle
is needed. The abstract display uses Finset.toList only to fix one order. -/
noncomputable def fsum {α : Type*} (s : Finset α) (f : α→QFormula) := foldSum (s.toList.map f)
noncomputable def fprod {α : Type*} (s : Finset α) (f : α→QFormula) := foldProd (s.toList.map f)

theorem fsum_eval {α : Type*} (s : Finset α) (f : α→QFormula) :
    (fsum s f).eval=∑j∈s,(f j).eval:=by
  rw [fsum,sum_eval,List.map_map]
  exact Finset.sum_map_toList _ _

theorem fprod_eval {α : Type*} (s : Finset α) (f : α→QFormula) :
    (fprod s f).eval=∏j∈s,(f j).eval:=by
  rw [fprod,prod_eval,List.map_map]
  exact Finset.prod_map_toList _ _

structure Good (A : Finset ℚ) (H : ℕ) (e : QFormula) : Prop where
  size : e.nodes≤H
  leaves : e.allLeaves (·∈A)

theorem sums_good {α : Type*} (s : Finset α) (f : α→QFormula) (A : Finset ℚ) (H R : ℕ)
    (base0 : 0∈A) (base1 : 1∈A) (count : s.card≤R) (ok : ∀i∈s,Good A H (f i)) :
    Good A (1+R*(H+1)) (fsum s f) ∧ Good A (1+R*(H+1)) (fprod s f) := by
  let xs:=s.toList.map f
  have all (e : QFormula) (h:e∈xs) : Good A H e := by
    rcases List.mem_map.mp h with ⟨j,hj,rfl⟩;apply ok;simpa using hj
  obtain ⟨sum,prod⟩:=fold_sizes xs H (fun e h=>(all e h).size)
  obtain ⟨sl,pl⟩:=fold_leaves (·∈A) base0 base1 xs (fun e h=>(all e h).leaves)
  have len : xs.length≤R:=by simpa [xs] using count
  have up:=Nat.add_le_add_left (Nat.mul_le_mul_right (H+1) len) 1
  exact ⟨⟨sum.trans up,sl⟩,⟨prod.trans up,pl⟩⟩

noncomputable def mob {α : Type*} [DecidableEq α] (s : Finset α) (f : Finset α→QFormula) :=
  fsum s.powerset (fun t=>mul (lit ((-1:ℚ)^(s\t).card)) (f t))

theorem mob_eval {α : Type*} [DecidableEq α] (s : Finset α) (f : Finset α→QFormula) :
    (mob s f).eval=coeff (fun q=>(f q).eval) s:=by simp only [mob,fsum_eval,eval,coeff]

def mobSize (D H : ℕ) := 1+2^D*(H+3)

theorem mob_good {α : Type*} [DecidableEq α] (s : Finset α) (f : Finset α→QFormula)
    (D H : ℕ) (A : Finset ℚ) (z : 0∈A) (one : 1∈A) (neg : -1∈A)
    (size : s.card≤D) (ok : ∀t⊆s,Good A H (f t)) : Good A (mobSize D H) (mob s f) := by
  have cnt : s.powerset.card≤2^D:=by rw [Finset.card_powerset];exact Nat.pow_le_pow_right (by decide) size
  have result:=(sums_good s.powerset (fun t=>mul (lit ((-1:ℚ)^(s\t).card)) (f t)) A (H+2) (2^D)
    z one cnt (by
      intro t ht
      obtain ⟨bound,leaves⟩:=ok t (Finset.mem_powerset.mp ht)
      refine ⟨by simp [nodes];omega,?_,leaves⟩
      rcases neg_one_pow_eq_or ℚ (s\t).card with sign|sign
      · simpa only [allLeaves,sign] using one
      · simpa only [allLeaves,sign] using neg)).1
  simpa [mob,mobSize,Nat.add_assoc] using result

end QFormula
end MatchingPTAS.Resources
