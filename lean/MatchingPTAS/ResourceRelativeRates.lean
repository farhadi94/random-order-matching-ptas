import MatchingPTAS.ResourceGeometryWidth
import MatchingPTAS.ResourceTreeWidth

/-! # All random probabilities of the geometric copy have controlled denominators -/
namespace MatchingPTAS.Resources
variable {n k cap b w : ℕ}

private theorem one_den (w : ℕ) : 1≤2^w := Nat.one_le_pow _ _ (by decide)

theorem fits_den (p : ℚ) (h : p.den≤2^w) : CoinFits p w := by
  unfold CoinFits clippedChance
  by_cases neg : p≤0
  · simp [max_eq_left neg,one_den]
  · rw [max_eq_right (le_of_not_ge neg)]
    by_cases top : 1≤p
    · simp [min_eq_left top,one_den]
    · simpa [min_eq_right (le_of_not_ge top)] using h

theorem fits_recip (d : ℕ) (h : d≤2^w) : CoinFits (1/(d:ℚ)) w := by
  apply fits_den
  by_cases zero : d=0
  · simp [zero,one_den]
  · simpa [one_div,Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero zero)] using h

theorem fits_second (d : ℕ) (h : d≤2^w) : CoinFits (1/((d:ℚ)-1)) w := by
  cases d with
  | zero=>simp [CoinFits,clippedChance,one_den]
  | succ d=>simpa using fits_recip d (by omega : d≤2^w)

theorem group_rates (j : Fin k) (S : ℕ) (p : ℚ) (t : ℕ→ℕ)
    (init : CoinFits p w) (size : ∀i,t i≤2^w) :
    requestsFit (groupPlan j S p t) w := by
  intro g z hz
  simp only [groupPlan,List.append_assoc,List.mem_append,List.mem_flatMap,List.mem_cons,List.mem_singleton,
    List.mem_nil_iff,false_or,or_false] at hz
  rcases hz with eq|h
  · cases eq;exact init
  rcases h with ⟨i,_,hi⟩|eq
  · rcases hi with eq|eq|eq|eq
    · cases eq;exact fits_recip _ (size _)
    · cases eq;exact fits_second _ (size _)
    · cases eq;exact fits_recip _ (size _)
    · cases eq
  · cases eq

/-- Computes every relevant probability from the parameters. The rate for
the second binomial quota uses the number remaining after the first quota. -/
theorem geometric_rate_width (code : CopyCode n k cap b) (g : Fin k→Geometry) (kern : Fin k→ScoreKernel)
    (root : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool)
    (groups : List (Fin k)) (L C H : ℕ) (positive : 0<L) (grades : ∀j,(g j).stages≤H*L)
    (size : ∀j i,(g j).inverseRate i≤2^w) (start : ∀j,(g j).initial.den≤2^w)
    (inc : Fin k→ℕ→PositiveRatio) (value : ∀j i,(g j).size i=(inc j i).val)
    (small : ∀j i,(inc j i).small (C*L)) (width : (C*H+H+1)*L^2≤w) :
    Bounds (configuredCode code g kern root) w ∧
    requestsFit (groups.flatMap (fun j=>groupPlan j (g j).stages (g j).initial (g j).inverseRate)) w := by
  constructor
  · constructor
    · intro j;exact fits_den _ (start j)
    · intro j i;exact fits_recip _ (size j i)
    · intro j s e
      dsimp only [suffixChance]
      split
      · exact fits_den 1 (by simp [one_den])
      · let a:=g (code.group j)
        have estimate (t : ℕ) : (a.prefix (min t a.stages)).den≤2^w := by
          have h:=prefix_probability_width a (inc (code.group j)) (min t a.stages) a.stages L C H positive
            (min_le_right ..) (grades _) (fun i _=>value _ i) (fun i _=>small _ i)
          exact h.2.le.trans (Nat.pow_le_pow_right (by decide) width)
        change CoinFits (min 1 (a.prefix (min _ a.stages))) w
        rw [min_def]
        split
        · exact fits_den 1 (by simp [one_den])
        · exact fits_den _ (estimate _)
  · intro j p hp
    obtain ⟨z,_,hz⟩:=List.mem_flatMap.mp hp
    exact group_rates z _ _ _ (fits_den _ (start z)) (size z) j p hz

end MatchingPTAS.Resources
