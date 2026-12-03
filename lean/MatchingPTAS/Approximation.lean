import MatchingPTAS.CausalVerifiedAccuracy

/-! Accuracy on general graphs, and the unit-weight and bipartite
specializations. The same one-pass program works for every input precision
and every graph on the given vertex set. -/
noncomputable section
namespace MatchingPTAS
open Resources Finset WeightBlocks
open CausalCall (streamLog)

theorem one_pass_accuracy (ε : ℝ) (he : 0<ε) :
    ∃(C : ℝ)(E : ℕ),0<C ∧ ∀n : ℕ,0<n → ∀δ : ℝ,0<δ → δ≤1 →
      ∃A : OnePass n,
        (∀B : ℕ,∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧
          Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
        ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧
          1-δ≤(A.successProbability G ε).toReal := by
  obtain ⟨τ,t,Q,s,e,C,E,pos,all⟩:=CausalCall.all_graph_accuracy ε he
  refine ⟨C,E,pos,?_⟩
  intro n hn δ hd one
  exact ⟨_,fun B=>(all n B hn δ hd one).1,(all n 1 hn δ hd one).2⟩

private theorem unit_good {n : ℕ} (G : GraphInput n) (ε : ℝ)
    (unit : ∀e∈G.edges,G.w e=1) (P : Finset (Edge n))
    (feas : Feasible G.edges P) (best : ∀Q,Feasible G.edges Q→Q.card≤P.card) (M : Finset (Edge n)) :
    G.good ε M ↔ Feasible G.edges M ∧ (1-ε)*(P.card:ℝ)≤(M.card:ℝ) := by
  have wt (S : Finset (Edge n)) (ok : Feasible G.edges S) : weight G.w S=(S.card:ℚ):=by
    rw [←unitWeight S]
    exact Finset.sum_congr rfl (fun e he=>unit e (ok.1 he))
  let T:=optimumMatching G.edges G.w
  obtain ⟨tf,tw⟩:=optimumMatching_spec G.edges G.w
  have lo:=tw P feas
  change weight G.w P≤weight G.w T at lo
  rw [wt P feas,wt T tf] at lo
  have eq : T.card=P.card:=le_antisymm (best T tf) (by exact_mod_cast lo)
  have opt : optimumWeight G.edges G.w=(P.card:ℚ):=(wt T tf).trans (congrArg Nat.cast eq)
  change (Feasible G.edges M ∧ _) ↔ _
  apply and_congr_right
  intro ok
  simp only [opt,wt M ok,Rat.cast_natCast]

/-- The unit-weight and bipartite conclusions hold for the very same
machine as the weighted conclusion and preserve its resource bounds. -/
theorem accuracy_specializes {n : ℕ} (A : OnePass n) (ε δ : ℝ)
    (accuracy : ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧
      1-δ≤(A.successProbability G ε).toReal) :
    (∀G : GraphInput n,∀M∈(A.output G).support,Feasible G.edges M) ∧
    (∀G : GraphInput n,(∀e∈G.edges,G.w e=1) → ∀P : Finset (Edge n),
      Feasible G.edges P → (∀Q,Feasible G.edges Q→Q.card≤P.card) →
      1-δ≤((A.output G).toOuterMeasure {M | Feasible G.edges M ∧ (1-ε)*(P.card:ℝ)≤(M.card:ℝ)}).toReal) ∧
    (∀G : {G : GraphInput n // ∃χ : Fin n→Bool,∀e∈G.edges,χ e.lo≠χ e.hi},
      1-δ≤(A.successProbability G.val ε).toReal) := by
  refine ⟨fun G=>(accuracy G).1,?_,fun G=>(accuracy G.val).2⟩
  intro G unit P feas best
  have ev : {M | G.good ε M}={M | Feasible G.edges M ∧ (1-ε)*(P.card:ℝ)≤(M.card:ℝ)}:=
    Set.ext (unit_good G ε unit P feas best)
  simpa only [OnePass.successProbability,ev] using (accuracy G).2

theorem one_pass_specializations (ε : ℝ) (he : 0<ε) :
    ∃(C : ℝ)(E : ℕ),0<C ∧ ∀n : ℕ,0<n → ∀δ : ℝ,0<δ → δ≤1 →
      ∃A : OnePass n,
        (∀B : ℕ,∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧
          Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
        (∀G : GraphInput n,∀M∈(A.output G).support,Feasible G.edges M) ∧
        (∀G : GraphInput n,(∀e∈G.edges,G.w e=1) → ∀P : Finset (Edge n),
          Feasible G.edges P → (∀Q,Feasible G.edges Q→Q.card≤P.card) →
          1-δ≤((A.output G).toOuterMeasure {M | Feasible G.edges M ∧
            (1-ε)*(P.card:ℝ)≤(M.card:ℝ)}).toReal) ∧
        (∀G : {G : GraphInput n // ∃χ : Fin n→Bool,∀e∈G.edges,χ e.lo≠χ e.hi},
          1-δ≤(A.successProbability G.val ε).toReal) := by
  obtain ⟨C,E,pos,all⟩:=one_pass_accuracy ε he
  refine ⟨C,E,pos,?_⟩
  intro n hn δ hd one
  obtain ⟨A,space,accuracy⟩:=all n hn δ hd one
  exact ⟨A,space,accuracy_specializes A ε δ accuracy⟩

end MatchingPTAS
