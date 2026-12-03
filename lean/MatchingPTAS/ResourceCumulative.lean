import MatchingPTAS.ResourcePhysicalStage
import MatchingPTAS.ResourceStageWidth
import Mathlib.Data.Rat.Lemmas

/-! # Precision of every prefix of a physical neighbor window

Although the stored balances use canonical rationals, during any one stage all
incoming contributions have the same denominator. Repetition inside a dense
window increases a numerator by only one bounded term at each endpoint.
-/
namespace MatchingPTAS.Resources
open SamplingDriver
variable {n : ℕ}

theorem canonical_width (x : SignedFraction) :
    x.val.num.natAbs ≤ x.num.natAbs ∧ x.val.den ≤ x.den := by
  have eq : x.val=mkRat x.num x.den := (Rat.mkRat_eq_div _ _).symm
  rw [eq,Rat.num_mkRat,Rat.den_mkRat,if_neg x.pos.ne',if_neg x.pos.ne']
  have dvd : ((x.den.gcd x.num.natAbs:ℕ):ℤ) ∣ x.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right ..)
  rw [Int.natAbs_ediv_of_dvd dvd,Int.natAbs_natCast]
  exact ⟨Nat.div_le_self ..,Nat.div_le_self ..⟩

private theorem consScore (a : Fin n→ℤ) (e : Edge n) (js : List (Edge n)) (v : Fin n) :
    scanNeighbors a (e::js) v=neighborTerm a e v+scanNeighbors a js v := by
  simp only [scanNeighbors_eq,List.map_cons,List.sum_cons]

/-- Applies to every prefix and every active mask, without a probabilistic
event. Neither the degree of v nor the sign of its neighbor scores matters. -/
theorem window_balance (T : Finset (Fin n)) (num : Fin n→ℤ) (den : ℕ)
    (js : List (Edge n)) (init : Vector ℚ n) (v : Fin n) :
    (js.foldl (updateQ T (fun u=>(num u:ℚ)/den)) init)[v.val] =
      init[v.val]+(scanNeighbors num (js.filter (fun e=>decide (e.lo∈T ∧ e.hi∈T))) v:ℚ)/den := by
  induction js generalizing init with
  | nil=>simp [scanNeighbors]
  | cons e js ih=>
    rw [List.foldl_cons,ih,updateQ_eq,update_at]
    by_cases active : e.lo∈T ∧ e.hi∈T
    · have yes : (fun s : Edge n=>decide (s.lo∈T ∧ s.hi∈T)) e=true := decide_eq_true active
      rw [List.filter_cons_of_pos (p:=fun s : Edge n=>decide (s.lo∈T ∧ s.hi∈T)) yes,consScore,Int.cast_add,add_div,add_assoc]
      unfold onlineContribution neighborTerm
      by_cases l : v=e.lo
      · simp [active,l]
      · by_cases h : v=e.hi
        · simp [active,h,Fin.ne_of_lt e.lt,Ne.symm (Fin.ne_of_lt e.lt)]
        · simp [active,l,Ne.symm l,h,Ne.symm h]
    · have no : ¬(fun s : Edge n=>decide (s.lo∈T ∧ s.hi∈T)) e=true := by simpa using active
      rw [List.filter_cons_of_neg (p:=fun s : Edge n=>decide (s.lo∈T ∧ s.hi∈T)) no];simp [onlineContribution,active]

/-- Concretely closes the canonical-rational issue in a cumulative balance:
append just one fraction per whole or partial stage. Its canonical numerator
and denominator fit the same quadratic-logarithmic budget. -/
theorem canonical_cumulative (xs : List SignedFraction) (K L A : ℕ) (pL : 0<L) (stages : xs.length≤K*L)
    (each : ∀x∈xs,|x.num|≤(2:ℤ)^(A*L) ∧ x.den≤2^(A*L)) :
    let q := (xs.map SignedFraction.val).sum
    q.num.natAbs < 2^((A*K+K+1)*L^2) ∧ q.den < 2^((A*K+K+1)*L^2) := by
  have hd := canonical_width (SignedFraction.sum xs)
  rw [SignedFraction.sum_val] at hd
  obtain ⟨hn,hh⟩ := cumulative_bits xs K L A pL stages each
  have nn : (SignedFraction.sum xs).num.natAbs < 2^((A*K+K+1)*L^2) := by
    rw [←Int.natCast_natAbs] at hn;exact_mod_cast hn
  exact ⟨hd.1.trans_lt nn,hd.2.trans_lt hh⟩

end MatchingPTAS.Resources
