import MatchingPTAS.SamplingSlotTransport
import MatchingPTAS.CausalStaticTickets
import MatchingPTAS.CausalOuterLottery
import MatchingPTAS.TrainingTapeLaw
import Mathlib.Probability.Distributions.Uniform

/-! A single law for the initial sample, chronological training observations,
the independent suffix hash, and an arbitrary subsequent computation. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Acquisition SamplingDriver Concentration EndpointSample
open scoped Classical NNReal

theorem fields_bind_event {α : Type} [Fintype α] {β : Type*} {m : ℕ}
    (μ : Fin m → PMF α) (next : (Fin m → α) → PMF β) (E : Set β) :
    (((independentFields μ).bind next).toOuterMeasure E).toReal =
      productMean μ (fun a => ((next a).toOuterMeasure E).toReal) := by
  induction m with
  | zero => simp [independentFields,productMean]
  | succ m ih =>
    rw [independentFields,PMF.bind_bind,finite_bind_event]
    change oneMean (μ 0) _ = oneMean (μ 0) _
    congr 1
    funext x
    rw [PMF.bind_map]
    exact ih _ _

private def zeroTape (X : TrainingTest n m) (positive : ∀i,0<X.digits i) : (l i : ℕ) → X.Tape l i
  | 0,_ => ()
  | l+1,i => (fun _=>⟨0,positive i⟩,fun _=>⟨0,positive i⟩,zeroTape X positive l (i+1))

def trainingTapeLaw (X : TrainingTest n m) (positive : ∀i,0<X.digits i) (l i : ℕ) : PMF (X.Tape l i) :=
  letI := X.tapeFintype l i
  letI : Nonempty (X.Tape l i) := ⟨zeroTape X positive l i⟩
  PMF.uniformOfFintype _

theorem tape_supported (X : TrainingTest n m) (positive : ∀i,0<X.digits i) (l i : ℕ)
    (t : X.Tape l i) : t∈(trainingTapeLaw X positive l i).support := by
  letI := X.tapeFintype l i
  letI : Nonempty (X.Tape l i) := ⟨zeroTape X positive l i⟩
  exact PMF.mem_support_uniformOfFintype t

theorem trainingTape_event {β : Type*} (X : TrainingTest n m) (positive : ∀i,0<X.digits i) (l i : ℕ)
    (next : X.Tape l i→PMF β) (E : Set β) :
    (((trainingTapeLaw X positive l i).bind next).toOuterMeasure E).toReal =
      X.tapeMean l i (fun t=>((next t).toOuterMeasure E).toReal) := by
  letI := X.tapeFintype l i
  letI : Nonempty (X.Tape l i) := ⟨zeroTape X positive l i⟩
  rw [finite_bind_event,X.tape_uniform]
  simp only [oneMean,trainingTapeLaw,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ←Finset.mul_sum]
  ring

def exposureLaw {β : Type*} {n m L : ℕ} (p : ℝ≥0) (hp : p≤1)
    (X : (Fin m→Bool)→TrainingTest n L) (N : ℕ) (digits : ∀a i,0<(X a).digits i)
    (d : (a : Fin m→Bool)→(X a).Tape N 0→Input n) (pos : ∀a i,0≤(X a).cfg.size i)
    (next : (a : Fin m→Bool)→(X a).Tape N 0→(Edge n→Bool)→PMF β) : PMF β :=
  (independentFields (fun _ : Fin m=>sampleCoin p hp)).bind fun a=>
    (trainingTapeLaw (X a) (digits a) N 0).bind fun t=>
      let rates:=arrivalBias (X a).cfg N (d a t).training
      (coinLaw rates (visible_rate_valid _ _ _ (pos a))).bind (next a t)

theorem exposure_event {β : Type*} {n m L : ℕ} (p : ℝ≥0) (hp : p≤1)
    (X : (Fin m→Bool)→TrainingTest n L) (N : ℕ) (digits : ∀a i,0<(X a).digits i)
    (d : (a : Fin m→Bool)→(X a).Tape N 0→Input n) (pos : ∀a i,0≤(X a).cfg.size i)
    (next : (a : Fin m→Bool)→(X a).Tape N 0→(Edge n→Bool)→PMF β) (E : Set β) :
    ((exposureLaw p hp X N digits d pos next).toOuterMeasure E).toReal =
    productMean (fun _ : Fin m=>sampleCoin p hp) (fun a=>(X a).tapeMean N 0 (fun t=>
      hashThen (X a).cfg N (d a t) (pos a) (next a t) E)) := by
  unfold exposureLaw
  rw [fields_bind_event]
  congr 1
  funext a
  rw [trainingTape_event]
  congr 1
  funext t
  exact finite_bind_event _ _ _

end MatchingPTAS.CausalCall
