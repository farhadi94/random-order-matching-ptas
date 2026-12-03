import MatchingPTAS.WeightFairAccuracy
import Mathlib.Data.Nat.Log

/-! The arbitrary-weight reduction can use exactly the dyadic base
in Section 6. Its confidence and storage bounds follow from the
existing fair-bit program by choosing its internal accuracy. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks OuterCut

def paperBase (ε : ℝ) : ℕ := 2^Nat.clog 2 ⌈20/ε⌉₊

theorem paper_base (ε : ℝ) (he : 0<ε) (small : ε<1) :
    let b:=paperBase ε
    20≤b ∧ 11/(b:ℝ)≤ε ∧ max 20 ⌈11/(11/(b:ℝ))⌉₊=b ∧
      ∀k : ℕ,20/ε≤((2^k:ℕ):ℝ) → b≤2^k := by
  intro b
  have cover : ⌈20/ε⌉₊≤b:=Nat.le_pow_clog (by decide) _
  have bound : (20:ℝ)/ε≤b:=(Nat.le_ceil _).trans (by exact_mod_cast cover)
  have ge : (20:ℝ)≤b:=((le_div_iff₀ he).mpr (by linarith)).trans bound
  have hb : 20≤b:=by exact_mod_cast ge
  have pos : (0:ℝ)<b:=by linarith
  have ratio : (11:ℝ)/(11/(b:ℝ))=b:=by field_simp
  refine ⟨hb,(div_le_iff₀ pos).mpr ?_,by rw [ratio,Nat.ceil_natCast,max_eq_right hb],?_⟩
  · linarith only [(div_le_iff₀ he).mp bound]
  · intro k h
    exact Nat.pow_le_pow_right (by decide) ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.ceil_le.mpr h))

private theorem accuracy_at_base (ε e : ℝ) (pos : 0<e) (le : e≤ε)
    (b : ℕ) (hb : 20≤b) (eq : max 20 ⌈11/e⌉₊=b) :
    ∃(τ : ℚ)(t : TuningInput (b^b) τ)(Q sRadius eRadius R H : ℕ)(C : ℝ)(E : ℕ),0<C ∧
      ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
      let a:=t.fixed n
      let h:=confidenceBits δ
      let L:=level b n h
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      let attempts:=retryExponent a.K R H 0 a.B (logBudget n (h+1))+2*(L+1)
      let big:=fun N=>t.fairLabeled t.rounds n (h+1) Q N attempts inputUnits
      let A:=wrapped hb n T sRadius eRadius h big
      (∀B : ℕ,∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧
        Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
      ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧
        1-δ≤(A.successProbability G ε).toReal := by
  subst b
  obtain ⟨τ,t,Q,s,z,R,H,C,E,pc,all⟩:=fair_accuracy e pos
  refine ⟨τ,t,Q,s,z,R,H,C,E,pc,?_⟩
  intro n hn δ hd one a h L T attempts big A
  obtain ⟨space,acc⟩:=all n hn δ hd one
  exact ⟨space,fun G=>⟨(acc G).1,(acc G).2.trans (success_monotone A G e ε le)⟩⟩

theorem paper_base_fair_accuracy (ε : ℝ) (he : 0<ε) (small : ε<1) :
    let b:=paperBase ε
    let hb:20≤b:=(paper_base ε he small).1
    ∃(τ : ℚ)(t : TuningInput (b^b) τ)(Q sRadius eRadius R H : ℕ)(C : ℝ)(E : ℕ),0<C ∧
      ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
      let a:=t.fixed n
      let h:=confidenceBits δ
      let L:=level b n h
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      let attempts:=retryExponent a.K R H 0 a.B (logBudget n (h+1))+2*(L+1)
      let big:=fun N=>t.fairLabeled t.rounds n (h+1) Q N attempts inputUnits
      let A:=wrapped hb n T sRadius eRadius h big
      (∀B : ℕ,∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧
        Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
      ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧
        1-δ≤(A.successProbability G ε).toReal := by
  intro b hb
  obtain ⟨_,le,eq,_⟩:=paper_base ε he small
  have pos : 0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
  exact accuracy_at_base ε (11/b) (div_pos (by norm_num) pos) le b hb eq

end MatchingPTAS.CausalCall
