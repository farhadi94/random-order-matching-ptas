import MatchingPTAS.ResourcePrecision
import MatchingPTAS.ResourceStorage

/-! # Comparing recovered physical matchings with their original weights -/
namespace MatchingPTAS.Resources
variable {n : ℕ}

def originalFraction (r : Record n) : SignedFraction :=
  ⟨r.weight.num,r.weight.den,r.weight.den_pos⟩

theorem originalFraction_val (r : Record n) : (originalFraction r).val=r.weight :=
  r.weight.num_div_den

def exactWeight (rs : List (Record n)) := SignedFraction.sum (rs.map originalFraction)

theorem exactWeight_val (rs : List (Record n)) : (exactWeight rs).val=(rs.map Record.weight).sum := by
  simp [exactWeight,SignedFraction.sum_val,List.map_map,Function.comp_def,originalFraction_val]

theorem exactWeight_bits (rs : List (Record n)) (B : ℕ)
    (h : ∀r∈rs,Fits B r.weight.num.natAbs ∧ Fits B r.weight.den) :
    let s := B*rs.length + (Nat.log 2 rs.length + 1)
    |(exactWeight rs).num| < (2:ℤ)^s ∧ (exactWeight rs).den < 2^s := by
  have row (x) (hx : x∈rs.map originalFraction) : |x.num|≤(2:ℤ)^B ∧ x.den≤2^B := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have hn := (h r hr).1.le
    constructor
    · change |r.weight.num|≤(2:ℤ)^B
      rw [←Int.natCast_natAbs]
      exact_mod_cast hn
    · exact (h r hr).2.le
  simpa only [exactWeight,List.length_map] using SignedFraction.sum_bits _ B row

/-- Exact weight comparison uses two signed products of positive denominators. -/
def atLeast (x y : SignedFraction) : Bool := decide (y.num*x.den≤x.num*y.den)

theorem atLeast_iff (x y : SignedFraction) : atLeast x y=true ↔ y.val≤x.val := by
  unfold atLeast SignedFraction.val
  rw [decide_eq_true_eq,div_le_div_iff₀ (by exact_mod_cast y.pos) (by exact_mod_cast x.pos)]
  exact_mod_cast Iff.rfl

/-- Compare one decoded result at a time. The incumbent is always an offered
record list (or the initially admissible empty matching). The bound on each
accumulator is exactWeight_bits and is independent of the number of copies. -/
def bestOriginal (offers : List (List (Record n))) (best : List (Record n)) : List (Record n) :=
  match offers with
  | [] => best
  | cur::tail => bestOriginal tail (if atLeast (exactWeight cur) (exactWeight best) then cur else best)

theorem bestOriginal_spec (offers : List (List (Record n))) (best : List (Record n)) :
    bestOriginal offers best∈best::offers ∧ ∀ xs∈best::offers,
      (xs.map Record.weight).sum≤((bestOriginal offers best).map Record.weight).sum := by
  induction offers generalizing best with
  | nil => simp [bestOriginal]
  | cons x xs ih =>
    have decision := atLeast_iff (exactWeight x) (exactWeight best)
    simp only [exactWeight_val] at decision
    unfold bestOriginal
    by_cases yes : atLeast (exactWeight x) (exactWeight best)=true
    · rw [if_pos yes]
      obtain ⟨src,top⟩ := ih x
      refine ⟨List.mem_cons_of_mem _ src,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact (decision.mp yes).trans (top _ List.mem_cons_self)
      · exact top _ h
    · rw [if_neg yes]
      obtain ⟨src,top⟩ := ih best
      refine ⟨?_,?_⟩
      · rcases List.mem_cons.mp src with eq|h
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact top _ List.mem_cons_self
        rcases List.mem_cons.mp h with rfl|h
        · exact (le_of_not_ge (fun h => yes (decision.mpr h))).trans (top _ List.mem_cons_self)
        · exact top _ (List.mem_cons_of_mem _ h)

end MatchingPTAS.Resources
