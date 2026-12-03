import MatchingPTAS.CausalAvailablePast

/-! A conditional bound at a numbered call is valid on the one common
physical run. The bound need only hold at attainable histories. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical ENNReal
variable {n k cap b m : ℕ}

theorem average_supported_risk {A B : Type} (p : PMF A) (q : A→PMF B) (E : Set B) (δ : ℝ) (pos : 0≤δ)
    (risk : ∀a∈p.support,((q a).toOuterMeasure E).toReal≤δ) :
    ((p.bind q).toOuterMeasure E).toReal≤δ := by
  have upper (z : PMF B) : z.toOuterMeasure E≠⊤:=by rw [PMF.toOuterMeasure_apply];exact z.tsum_coe_indicator_ne_top E
  have bound : (p.bind q).toOuterMeasure E≤ENNReal.ofReal δ := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc
      _≤∑'a,p a * ENNReal.ofReal δ := by
        apply ENNReal.tsum_le_tsum;intro a
        by_cases yes : a∈p.support
        · apply mul_le_mul_right
          rw [←ENNReal.ofReal_toReal (upper (q a))]
          exact ENNReal.ofReal_le_ofReal (risk a yes)
        · simp [(p.apply_eq_zero_iff a).mpr yes]
      _=ENNReal.ofReal δ:=by rw [ENNReal.tsum_mul_right,p.tsum_coe,one_mul]
  simpa [pos] using ENNReal.toReal_mono ENNReal.ofReal_ne_top bound

theorem master_risk (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (early late : List (Window k×Request)) (G : GraphInput n) (id : Edge n↪Fin m)
    (D : ℕ) (j : Fin k)
    (cold : ∀w∈early.map Prod.fst,∀u : Fin k,j.val≤u.val→freezer w≠some (c.group u))
    (E : Set (Master n k cap b m D)) (δ : ℝ) (nonnegative : 0≤δ) :
    let full:=independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)
    let col:=dates D m (c.prefixRates j)
    let past:=fun tab h=>physicalRequests c guard D id tab early (h,G.records)
    let finish:=fun tab s=>(physicalRequests c guard D id tab late s).bind (finishMaster c guard D id tab)
    (∀h∈(tracedStart colors guard).support,∀tab∈full.support,∀s∈(past tab h).support,
      consumed G s→blank j.val s.1→
      ((col.bind (fun v=>finish (patchField tab j v) s)).toOuterMeasure E).toReal≤δ) →
    ((masterLaw c colors guard (early++late) G id D).toOuterMeasure E).toReal≤δ := by
  intro full col past finish run
  rw [master_cut c colors guard early late G id D j cold]
  apply average_supported_risk _ _ _ _ nonnegative;intro h hh
  apply average_supported_risk _ _ _ _ nonnegative;intro tab present
  apply average_supported_risk _ _ _ _ nonnegative;intro s hs
  have ready:=cut_ready c colors guard early G id D j.val tab cold h hh s hs
  exact run h hh tab present s hs ready.1 ready.2

end MatchingPTAS.CausalCall
