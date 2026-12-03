import MatchingPTAS.CausalConfiguredCoins
import MatchingPTAS.ResourceFairTrace

/-! Finite fair-bit copies for compositions that can stop on a prefix,
including horizon guesses and rational-weight classes. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks OuterCut
variable {W : ℕ} {τ : ℚ}

def TuningInput.fairLabeled (t : TuningInput W τ) (I n h Q N attempts : ℕ) (unit : Record n→ℕ) : Labeled n :=
  let a:=t.program I n scoreDen
  Resources.fairLabeled (a.code (cap:=t.capacity I n) unit) (frameGuard (Q*logBudget n h^2))
    (packedColorTree n a.seedTime (outerRowSlots a.seedTime)) a.schedule N attempts

theorem TuningInput.fair_matching (t : TuningInput W τ) (I n h Q N attempts : ℕ) (unit : Record n→ℕ) :
    AlwaysMatching (t.fairLabeled I n h Q N attempts unit) := Resources.fairLabeled_matching _ _ _ _ N attempts

theorem TuningInput.fair_prefix (t : TuningInput W τ) (I n h Q N attempts : ℕ) (unit : Record n→ℕ)
    (xs : List (Record n)) :
    let F:=(t.fairLabeled I n h Q N attempts unit).core
    let E:=(t.labeled I n h Q N unit).core
    (F.read F.start xs).support⊆(E.read E.start xs).support := by
  intro F E
  let a:=t.program I n scoreDen
  let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
  let op:=a.code (cap:=t.capacity I n) unit
  let wide:=Q*logBudget n h^2
  have base:=fair_prefix_support op (frameGuard wide) colors a.schedule N attempts xs
  have correct : colors.law=physicalColors n a.seedTime:=packed_color_law ..
  rw [correct] at base
  exact base

theorem TuningInput.fair_known_space (t : TuningInput W τ) (I Q : ℕ) :
    ∃Z : ℕ,∀ n h B N attempts : ℕ,0<n → N≤n*n → ∀unit : Record n→ℕ,
      let A:=(t.fairLabeled I n h Q N attempts unit).core
      let Λ:=logBudget n h
      Nonempty (InputStates A B (n*n) ↪ Fin (2^(Z*n*Λ^4*(B+Λ)))) := by
  obtain ⟨Z,small⟩:=t.known_space I Q
  refine ⟨Z,?_⟩
  intro n h B N attempts pos lim unit A Λ
  let E:=(t.labeled I n h Q N unit).core
  let inc : InputStates A B (n*n) ↪ InputStates E B (n*n) :=
    { toFun:=fun x=>⟨x.1,by
        obtain ⟨xs,hxs,r,live⟩:=x.2
        exact ⟨xs,hxs,r,t.fair_prefix I n h Q N attempts unit xs live⟩⟩
      inj' := fun _ _ eq=>Subtype.ext (Subtype.mk.inj eq) }
  obtain ⟨e⟩:=small n h B N pos lim unit
  exact ⟨inc.trans e⟩

/-- The parameters are fixed before reading the original order. Their
accuracy comparison holds for each complete order separately. -/
theorem TuningInput.online_coins (t : TuningInput W τ) (I Q : ℕ) :
    ∃s M H A : ℕ,∀{n : ℕ},0<n → ∀ (h slack : ℕ) (xs : List (Record n)),xs.length≤n^2 →
    ∀(unit : Record n→ℕ) (event : Finset (Edge n)→Bool),
      let a:=t.program I n scoreDen
      let Λ:=logBudget n h
      let cap:=t.capacity I n
      let width:=Q*Λ^2
      let N:=xs.length
      let attempts:=retryExponent a.K A H 0 a.B Λ+slack
      let M₁:=(t.labeled I n h Q N unit).core
      let M₂:=(t.fairLabeled I n h Q N attempts unit).core
      let tree:=a.bitTree (cap:=cap) width unit xs
      tree.worstBits attempts≤treeBudget N a.schedule.length a.K cap (a.B*n)*(attempts*geometricWord s M H Λ) ∧
        ((((M₁.read M₁.start xs).bind M₁.finish).map event) true).toReal-(1/2:ℝ)^slack ≤
          ((((M₂.read M₂.start xs).bind M₂.finish).map event) true).toReal := by
  obtain ⟨s,M,H,A,all⟩:=t.configured_coins I Q
  refine ⟨s,M,H,A,?_⟩
  intro n hn h slack xs len unit event a Λ cap width N attempts M₁ M₂ tree
  obtain ⟨size,accuracy⟩:=all hn h slack xs len unit event
  refine ⟨size,accuracy.trans ?_⟩
  let F:=fairCopy (a.code (cap:=cap) unit) (frameGuard width)
    (packedColorTree n a.seedTime (outerRowSlots a.seedTime)) a.schedule N attempts
  have eq : tree.fairLaw attempts=(F.read F.start xs).bind F.finish:=fair_tree_law ..
  have good:=CoinPlan.capped_le_fair attempts tree event
  rw [eq] at good;exact good

end MatchingPTAS.CausalCall
