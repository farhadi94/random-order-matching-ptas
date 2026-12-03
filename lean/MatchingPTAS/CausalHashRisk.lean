import MatchingPTAS.CausalHashLaw
import MatchingPTAS.CausalKnownSuccess

/-! Per-slot risk on the same physical frame law used in the final union
bound. Condition only on the realized training history; the fresh product
of original-label suffix tickets is sampled after that history. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset SamplingDriver Acquisition Sampling Concentration LoadTransfer Resources PriceRound Price
open scoped Classical
variable {n W cap b D I O : ℕ}

structure StageRisk {Ω H : Type*} [DecidableEq Ω] [DecidableEq H]
    (worlds : Finset Ω) (cfg : Ω → Config n) (N : ℕ) (d : Ω → Input n)
    (J : Ω → Finset (Edge n)) (a : Ω → RankBudget n) (k : ℕ) (u loss : ℚ)
    (ξ budget : ℝ) (eps : ℕ → ℝ) where
  residual : Ω → ℕ → Finset (Edge n)
  space : Ω → SpaceBudget n
  owner : Ω → Edge n → Fin k
  cover : Ω → Fin k → Fin n
  other : Finset Ω
  bad : ℕ → Finset Ω
  history : ℕ → Ω → H
  extra : (other.card:ℝ)≤ξ*worlds.card
  sub : ∀i<N,bad i⊆worlds
  adapted : ∀i<N,∀v∈worlds,∀w∈worlds,history i v=history i w → ∀j < i,v∈bad j ↔ w∈bad j
  conditional : ∀i<N,∀w∈worlds,(∀j < i,w∉bad j) →
    (((bad i).filter (fun v=>history i v=history i w)).card:ℝ) ≤
    eps i*((worlds.filter (fun v=>history i v=history i w)).card:ℝ)
  estimates : ∀w∈worlds,w∉other → (∀i<N,w∉bad i) →
    (∀i≤N,(d w).suffix.toFinset⊆residual w i) ∧ GoodRank (cfg w) N (d w) (residual w) (a w) ∧
    GoodSpace (cfg w) N (d w) (residual w) (a w) (space w) ∧
    (∀e∈(d w).suffix.toFinset,e.Incident (cover w (owner w e))) ∧
    (a w).comparison.card=benchmark (J w) (a w).F ∧
    ((a w).comparison.card:ℚ)/33-loss≤rankCutoff (cfg w) N (d w) (a w) u ∧
    intensityBudget N (a w) (space w)≤budget

/-- A history may be used to reconstruct any future frame, including its
guard. The uniform history and own suffix hash need only have the indicated
event marginal. Actual identification compares edge sets, never values of
two weighted matchings on different histories. -/
theorem staged_slot_risk {Ω H : Type*} [DecidableEq Ω] [DecidableEq H] (worlds : Finset Ω)
    (hne : worlds.Nonempty) (cfg : Ω → Config n) (N hard small : ℕ) (fits : small≤hard) (d : Ω → Input n)
    (nonneg : ∀ω i,0≤(cfg ω).size i) (J : Ω → Finset (Edge n)) (a : Ω → RankBudget n)
    (k : ℕ) (hk : 0<k) (u loss : ℚ) (hu : 0≤u) (ξ budget : ℝ) (eps : ℕ → ℝ) (hε : ∀i<N,0≤eps i)
    (cert : StageRisk (H:=H) worlds cfg N d J a k u loss ξ budget eps)
    (G : GraphInput n) (w : Edge n → ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
    (hW : 0<W) (P : Finset (Edge n)) (ε κ τ C radius : ℝ) (T : ℕ → ℕ) (encode : Test W τ → Fin D)
    (o : Fin O) (i : Fin I) (p : Test W τ)
    (trace : Ω → (Edge n → Bool) → SampledRun n (O*(I+1)*D) cap b G)
    (law : PMF (SampledRun n (O*(I+1)*D) cap b G)) :
    let E:=physicalFailure G w bounds P ε κ τ (1/33) C radius hW T encode (.inr (.inr (.inr (o,i,p))))
    (law.toOuterMeasure E≤(afterHash worlds hne cfg N d nonneg trace).toOuterMeasure E) →
    (∀ω∈worlds,∀z,let run:=trace ω z
      let s:=run.series w bounds o.val
      run.stopped=false → (rawSelected (d ω) z).card<small →
      J ω=(s.J i.val).filter (fun e=>publicTest (s.data hW i.val) τ p e) ∧
      (a ω).F=boolSet (vertexTest (s.data hW i.val) τ p (testPrices s hW τ T i.val)) ∧
      returned hard (d ω) z⊆UnknownLength.edgeSet (s.eligibleSlot hW τ i.val p (assigned o i.val I (encode p))) ∧
      (loss:ℝ)≤((1/33:ℝ)*(s.data hW i.val).mu τ/4)*run.scale) →
    (law.toOuterMeasure E).toReal≤(ξ+∑j∈range N,eps j)+Real.exp (-2*(u:ℝ)^2/k)+Real.exp (budget-small*Real.log 2) := by
  intro E marginal routes
  have basic:=physical_acquisition_from_stages worlds cert.other hne cfg N hard small fits d nonneg J a
    cert.residual cert.space k hk cert.owner cert.cover u loss hu ξ budget cert.bad cert.history eps hε
    cert.extra cert.sub cert.adapted cert.conditional cert.estimates
  have fin : (afterHash worlds hne cfg N d nonneg trace).toOuterMeasure E≠⊤ := by
    rw [PMF.toOuterMeasure_apply];exact PMF.tsum_coe_indicator_ne_top _ _
  have step:=ENNReal.toReal_mono fin marginal
  rw [afterHash_event] at step
  apply step.trans
  apply le_trans _ basic.2
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro ω hω
  apply Rat.cast_le.mpr
  apply Sampling.mean_mono _ (visible_rate_valid _ _ _ (nonneg ω))
  intro z
  by_cases bad : trace ω z∈E
  · rw [if_pos bad]
    have splitBad : optimumWeight (internalEdges (returned hard (d ω) z) (a ω).F) (fun _=>1)≤
          (benchmark (J ω) (a ω).F:ℚ)/33-loss ∨ small≤(rawSelected (d ω) z).card ∨ small≤(returned hard (d ω) z).card := by
      by_contra! ok
      change (trace ω z).stopped=false ∧ ¬slotRank _ _ _ _ _ _ _ _ _ at bad
      obtain ⟨edge,mask,kept,cal⟩:=routes ω hω z bad.1 ok.2.1
      exact bad.2 (routed_rank _ hW τ _ T _ p _ _ _ _ loss edge mask kept cal ok.1)
    rw [if_pos splitBad]
  · rw [if_neg bad]
    split <;> norm_num

end MatchingPTAS.CausalCall
