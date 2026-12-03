import MatchingPTAS.CausalFirstFault
import MatchingPTAS.CausalConfidenceBudget

/-! Prospective archive faults are ordered by the physical freeze.
Afterwards all numerical tests may be read from the one final journal.
Bounds for those tests only have to hold if every archive certificate
passed, even if they concern a much earlier sampled window. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset
open scoped Classical ENNReal
variable {K L : ℕ} {Γ : Type}

def lateFailure (slot : Fin K→Set Γ) (E : Set Γ) : Set Γ :=
  {z|z∈E ∧ ∀j,z∉slot j}

def orderedFailures (early : Fin K→Set Γ) (late : Fin L→Set Γ) (i : Fin (K+L)) : Set Γ :=
  Fin.addCases early late i

theorem early_first (e : Fin K→Set Γ) (f : Fin L→Set Γ) (i : Fin K) :
    firstFault (orderedFailures e f) (Fin.castAdd L i)=firstFault e i := by
  ext z
  simp only [firstFault,Set.mem_setOf_eq,orderedFailures,Fin.addCases_left]
  apply and_congr_right;intro _
  constructor
  · intro all j hj
    simpa using all (Fin.castAdd L j) (show Fin.castAdd L j<Fin.castAdd L i from hj)
  · intro all j
    refine Fin.addCases ?_ ?_ j
    · intro v hv;simpa using all v (show v < i from hv)
    · intro v hv
      have bad : K + v.val < i.val := hv
      omega

theorem late_first_subset (e : Fin K→Set Γ) (f : Fin L→Set Γ) (j : Fin L) :
    firstFault (orderedFailures e f) (Fin.natAdd K j)⊆lateFailure e (f j) := by
  intro z hz
  refine ⟨by simpa [orderedFailures] using hz.1,?_⟩
  intro i
  have before : Fin.castAdd L i<Fin.natAdd K j:=by change i.val<K+j.val;omega
  simpa [orderedFailures] using hz.2 (Fin.castAdd L i) before

theorem ordered_risk (p : PMF Γ) (e : Fin K→Set Γ) (f : Fin L→Set Γ)
    (a : Fin K→ℝ) (b : Fin L→ℝ)
    (archive : ∀i,(p.toOuterMeasure (firstFault e i)).toReal≤a i)
    (observed : ∀j,(p.toOuterMeasure (lateFailure e (f j))).toReal≤b j) :
    ∀i,(p.toOuterMeasure (firstFault (orderedFailures e f) i)).toReal≤Fin.addCases a b i := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j;simpa only [early_first,Fin.addCases_left] using archive j
  · intro j
    rw [Fin.addCases_right]
    have finite : p.toOuterMeasure (lateFailure e (f j))≠⊤:=by
      rw [PMF.toOuterMeasure_apply];exact p.tsum_coe_indicator_ne_top _
    exact (ENNReal.toReal_mono finite (p.toOuterMeasure.mono (late_first_subset e f j))).trans (observed j)

theorem ordered_clear (e : Fin K→Set Γ) (f : Fin L→Set Γ) (z : Γ)
    (clear : ∀i,z∉orderedFailures e f i) : (∀i,z∉e i) ∧ ∀j,z∉f j := by
  exact ⟨fun i=>by simpa [orderedFailures] using clear (Fin.castAdd L i),
    fun j=>by simpa [orderedFailures] using clear (Fin.natAdd K j)⟩

end MatchingPTAS.CausalCall
