import MatchingPTAS.WeightPublicBitBound
import MatchingPTAS.CausalConfiguredFair
import MatchingPTAS.WeightOrderTransfer
import MatchingPTAS.WeightRetrySpace

/-! Accuracy and working-state encoding for the one-pass fair-bit program.
Every individual rational coin has a public finite retry limit. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks OuterCut
open scoped Classical

theorem fair_accuracy (ε : ℝ) (he : 0<ε) :
    let b:=max 20 ⌈11/ε⌉₊
    ∃(τ : ℚ)(t : TuningInput (b^b) τ)(Q sRadius eRadius R H : ℕ)(C : ℝ)(E : ℕ),0<C ∧
      ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
      let a:=t.fixed n
      let h:=confidenceBits δ
      let L:=level b n h
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      let attempts:=retryExponent a.K R H 0 a.B (logBudget n (h+1))+2*(L+1)
      let big:=fun N=>t.fairLabeled t.rounds n (h+1) Q N attempts inputUnits
      let A:=wrapped (le_max_left 20 ⌈11/ε⌉₊) n T sRadius eRadius h big
      (∀B : ℕ,∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧
        Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
      ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧
        1-δ≤(A.successProbability G ε).toReal := by
  intro b
  have hb : 20≤b:=le_max_left _ _
  obtain ⟨τ,t,Q,s,e,accuracy⟩:=retry_transfer ε he
  let I:=t.rounds
  obtain ⟨coef,exp,H,R,coins⟩:=t.online_coins I Q
  obtain ⟨Z,E,storage⟩:=retry_space hb t I Q (t.errorCount I)
  obtain ⟨C,pos,publicSize⟩:=public_bits Z E
  refine ⟨τ,t,Q,s,e,R,H,C,E,pos,?_⟩
  intro n hn δ hd one a h L T attempts big A
  constructor
  · intro B
    refine ⟨Z*n*logBudget n h^E*(B+logBudget n h),publicSize n B hn δ hd one,?_⟩
    apply storage n B h s e hn big
    intro j _
    exact ⟨{toFun:=fun x=>⟨x.1,by
                  obtain ⟨xs,len,small,live⟩:=x.2
                  exact ⟨xs,len,small,t.fair_prefix I n (h+1) Q j attempts inputUnits xs live⟩⟩
            inj':=fun _ _ eq=>Subtype.ext (Subtype.mk.inj eq)}⟩
  · apply accuracy n hn δ hd one big
    intro G _
    apply success_from_orders
    intro xs hx
    have card : xs.length=G.edges.card:=(PrefixOrders.order_length (S:=G.records) hx).trans (records_card G)
    have len : xs.length≤n^2:=by rw [card,pow_two];exact edge_count_cap G
    let event:=fun M=>decide (G.good (2*t.ε) M)
    have run:=(coins hn (h+1) (2*(L+1)) xs len inputUnits event).2
    rw [card] at run
    exact run

end MatchingPTAS.CausalCall
