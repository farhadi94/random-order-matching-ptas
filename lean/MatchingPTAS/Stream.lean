import MatchingPTAS.Model
import Mathlib.Data.List.Permutation
import Mathlib.Probability.Distributions.Uniform

/-! Uniform arrival order of the original weighted edges and the semantics of one pass. -/
namespace MatchingPTAS

open scoped ENNReal

/-- A fixed input to the randomized algorithm. The stream presents only listed edges and
their weights; a transition receives just the current record. -/
structure GraphInput (n : ℕ) where
  edges : Finset (Edge n)
  w : Edge n → ℚ
  positive : ∀ e ∈ edges, 0 < w e

variable {n : ℕ}

def GraphInput.records (G : GraphInput n) : Finset (Record n) :=
  G.edges.attach.map
    ⟨fun e => ⟨e.val, G.w e.val, G.positive e.val e.property⟩,
     fun _ _ h => Subtype.ext (congrArg Record.edge h)⟩

@[simp] theorem GraphInput.mem_records (G : GraphInput n) (x : Record n) :
    x ∈ G.records ↔ x.edge ∈ G.edges ∧ x.weight = G.w x.edge := by
  constructor
  · rintro h
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h
    exact ⟨e.property, rfl⟩
  · rintro ⟨he, hw⟩
    apply Finset.mem_map.mpr
    refine ⟨⟨x.edge, he⟩, Finset.mem_attach _ _, ?_⟩
    cases x with
    | mk edge val pos =>
      change val = G.w edge at hw
      subst val
      rfl

/-- Every linear order of the input records is equally likely. This distribution is the
input model; the streaming machine never materializes the list of permutations. -/
noncomputable def GraphInput.orders (G : GraphInput n) : Finset (List (Record n)) :=
  G.records.toList.permutations.toFinset

theorem GraphInput.mem_orders (G : GraphInput n) (s : List (Record n)) :
    s ∈ G.orders ↔ s.Perm G.records.toList := by simp [GraphInput.orders]

theorem GraphInput.orders_nonempty (G : GraphInput n) : G.orders.Nonempty :=
  ⟨G.records.toList, (G.mem_orders _).mpr (.refl _)⟩

noncomputable def GraphInput.uniformOrder (G : GraphInput n) : PMF (List (Record n)) :=
  PMF.uniformOfFinset G.orders G.orders_nonempty

theorem GraphInput.uniformOrder_mass (G : GraphInput n) (s : List (Record n))
    (h : s.Perm G.records.toList) :
    G.uniformOrder s = (G.edges.card.factorial : ℝ≥0∞)⁻¹ := by
  rw [GraphInput.uniformOrder, PMF.uniformOfFinset_apply_of_mem _ ((G.mem_orders s).mpr h)]
  have hnodup := List.nodup_permutations _ G.records.nodup_toList
  have count : G.orders.card = G.edges.card.factorial := calc
    _ = G.records.toList.permutations.length := List.toFinset_card_of_nodup hnodup
    _ = G.edges.card.factorial := by simp [List.length_permutations, records]
  rw [count]

theorem GraphInput.uniformOrder_support (G : GraphInput n) (s : List (Record n)) :
    s ∈ G.uniformOrder.support ↔ s.Perm G.records.toList := by
  rw [GraphInput.uniformOrder, PMF.mem_support_uniformOfFinset_iff, G.mem_orders]

/-- Transitions have no access to future edges, the input length, or the range of weights.
The state and resource costs of the implemented algorithm must be supplied separately. -/
structure OnePass (n : ℕ) where
  State : Type
  start : PMF State
  step : State → Record n → PMF State
  finish : State → PMF (Finset (Edge n))

noncomputable def OnePass.read (A : OnePass n) (p : PMF A.State)
    (s : List (Record n)) : PMF A.State :=
  s.foldl (fun q x => q.bind (fun st => A.step st x)) p

theorem OnePass.read_append (A : OnePass n) (p : PMF A.State) (s t : List (Record n)) :
    A.read p (s ++ t) = A.read (A.read p s) t := List.foldl_append

noncomputable def OnePass.output (A : OnePass n) (G : GraphInput n) : PMF (Finset (Edge n)) :=
  G.uniformOrder.bind (fun s => (A.read A.start s).bind A.finish)

/-- Actual output feasibility and approximation are tested on the same sample. -/
def GraphInput.good (G : GraphInput n) (ε : ℝ) (M : Finset (Edge n)) : Prop :=
  Feasible G.edges M ∧ (1 - ε) * (optimumWeight G.edges G.w : ℝ) ≤ (weight G.w M : ℝ)

noncomputable def OnePass.successProbability (A : OnePass n) (G : GraphInput n) (ε : ℝ) : ℝ≥0∞ :=
  (A.output G).toOuterMeasure {M | G.good ε M}

end MatchingPTAS
