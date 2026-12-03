import MatchingPTAS.CausalCallEligibility
import MatchingPTAS.CausalCallProgress

/-! Public routing of each original weighted record uses its two public
cut bits and its recorded weight. All vertex eligibility information and
price upper bounds remain in the sampled induced-subgraph predicate. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength Finset PriceRound
open scoped Classical
variable {n k cap b : ℕ}

def cutBit (χ : Vector (Finset (Fin n)) b) (c : Fin b) (v : Fin n) : Bool :=
  decide (v∈χ[c.val])

def routePrice (cut : Fin k→Fin b) (limit : Fin k→ℚ) (χ : Vector (Finset (Fin n)) b)
    (j : Fin k) (x : Record n) : Bool :=
  decide (cutBit χ (cut j) x.edge.lo ≠ cutBit χ (cut j) x.edge.hi ∧ limit j≤x.weight)

theorem route_price_check (a : RoundData n) (τ : ℝ) (p : Test a.W τ)
    (cut : Fin k→Fin b) (limit : Fin k→ℚ) (χ : Vector (Finset (Fin n)) b)
    (j : Fin k) (x : Record n)
    (side : a.side=cutBit χ (cut j))
    (thresholds : (limit j:ℝ)=threshold a.W τ p.1+threshold a.W τ p.2+4*τ)
    (weight : (x.weight:ℝ)=a.wr x.edge) :
    routePrice cut limit χ j x=publicTest a τ p x.edge := by
  unfold routePrice publicTest
  apply decide_eq_decide.mpr
  rw [side,←thresholds,←weight]
  exact and_congr_right' (Rat.cast_le (K:=ℝ)).symm

/-- Isolating the public candidate graph from any original frozen-mask
state produces exactly the edge predicate in the weighted price progress
lemma for the corresponding test. -/
theorem actual_price_input (D : ℕ) (base : CopyCode n k cap b)
    (cut : Fin k→Fin b) (limit : Fin k→ℚ) (s : Frame n k cap b) (j : Fin k)
    (votes : Record n→Vector Bool k) (U : Finset (Record n)) (unseen : ∀x∈U,x∉sourceRows s.boxes)
    (a : RoundData n) (τ : ℝ) (p : Test a.W τ) (side : a.side=cutBit s.colors (cut j))
    (thresholds : (limit j:ℝ)=threshold a.W τ p.1+threshold a.W τ p.2+4*τ)
    (weight : ∀x∈U,(x.weight:ℝ)=a.wr x.edge)
    (available : edgeSet (U \ tagged s.boxes votes (startSlot D j).val U)=a.J) :
    edgeSet (U.filter (fun x=>(configured D base (routePrice cut limit)).candidate s.colors j (votes x) x))=
      a.J.filter (fun e=>publicTest a τ p e) := by
  rw [physical_candidates D base _ s j votes U unseen,←available]
  let R := U \ tagged s.boxes votes (startSlot D j).val U
  have eq (x) (hx : x∈R) := route_price_check a τ p cut limit s.colors j x side thresholds (weight x (mem_sdiff.mp hx).1)
  ext e
  simp only [edgeSet,mem_filter,mem_image]
  constructor
  · rintro ⟨x,⟨hx,good⟩,rfl⟩;exact ⟨⟨x,hx,rfl⟩,(eq x hx) ▸ good⟩
  · rintro ⟨⟨x,hx,rfl⟩,good⟩;exact ⟨x,⟨hx,(eq x hx).symm ▸ good⟩,rfl⟩

end MatchingPTAS.CausalCall
