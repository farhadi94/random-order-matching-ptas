import MatchingPTAS.StageClockLaw
import MatchingPTAS.ClockPrefixTraining
import MatchingPTAS.EndpointSample

/-! At a call boundary all earlier selectors may be fixed from the observed
record prefix and their previous private coins. On the remaining clock
rectangle, use a fresh independent time for each stored record and the
physical time for every unseen record. The two groups have the same
conditional joint interval-classification law. -/
namespace MatchingPTAS.CausalCall
open Finset ClockHistory Concentration
open scoped NNReal ENNReal
variable {m : ℕ} {T B D : Type} [Fintype T] [DecidableEq T]

def observe (past : Finset T) (ω : Fin m → T) (i : Fin m) : Option T :=
  if ω i ∈ past then some (ω i) else none

theorem history_fiber (past : Finset T) (ω₀ : Fin m → T) :
    univ.filter (fun ω => observe past ω=observe past ω₀)=
      Fintype.piFinset (allowed (observe past ω₀) (univ \ past)) := by
  classical
  ext ω
  simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,funext_iff]
  apply forall_congr';intro i
  by_cases h₀ : ω₀ i ∈ past <;> by_cases hi : ω i ∈ past <;> simp_all [observe,allowed]
  exact fun eq => hi (eq ▸ h₀)

/-- Fixing any selector data computed from the revealed transcript and a
fixed old random tape does not further restrict the future clocks. -/
theorem history_with_selectors [DecidableEq D] (past : Finset T) (ω₀ : Fin m → T)
    (selectors : (Fin m → Option T) → D) :
    univ.filter (fun ω => observe past ω=observe past ω₀ ∧
      selectors (observe past ω)=selectors (observe past ω₀)) =
      Fintype.piFinset (allowed (observe past ω₀) (univ \ past)) := by
  classical
  rw [←history_fiber]
  ext ω; simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.left,fun h => ⟨h,congrArg selectors h⟩⟩

def replayDomain (seen : Fin m → Option T) (rest : Finset T) (i : Fin m) :=
  (allowed seen rest i) ×ˢ rest
def mixedTime (seen : Fin m → Option T) (i : Fin m) (t : T × T) : T :=
  if (seen i).isSome then t.2 else t.1

omit [Fintype T] in
/-- The rate is independent of the previous transcript even for observables
simultaneously depending on old and unseen records. The second component
of the clock pair is used only for the in-memory replay. -/
theorem mixed_fiber_ratio (seen : Fin m → Option T) (rest A : Finset T) (hr : rest.Nonempty) (i : Fin m) :
    (((replayDomain seen rest i).filter (fun t => mixedTime seen i t ∈ A)).card:ℝ) /
      (replayDomain seen rest i).card = ((rest ∩ A).card:ℝ)/rest.card := by
  classical
  have pos : (rest.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hr).ne'
  cases h : seen i with
  | none =>
    have s : (replayDomain seen rest i).filter (fun t => mixedTime seen i t ∈ A)=(rest ∩ A) ×ˢ rest := by
      ext ⟨a,b⟩;simp only [replayDomain,mixedTime,allowed,h,mem_product,mem_filter,mem_inter,
        Option.isSome_none,Bool.false_eq_true,if_false];tauto
    rw [s]; simp only [replayDomain,allowed,h,card_product,Nat.cast_mul];field_simp
  | some a =>
    have s : (replayDomain seen rest i).filter (fun t => mixedTime seen i t ∈ A)=
        {a} ×ˢ (rest ∩ A) := by
      ext ⟨u,v⟩;simp only [replayDomain,mixedTime,allowed,h,mem_product,mem_filter,mem_inter,
        Option.isSome_some,if_true];tauto
    rw [s];simp [replayDomain,allowed,h]

theorem mixed_law [Fintype B] [DecidableEq B] (seen : Fin m → Option T) (rest : Finset T) (hr : rest.Nonempty)
    (phase : T → B) (μ : PMF B)
    (rate : ∀ b, ((rest.filter (fun t => phase t=b)).card:ℝ)/rest.card=(μ b).toReal)
    (f : (Fin m → B) → ℝ) :
    (∑ z ∈ Fintype.piFinset (replayDomain seen rest),f (fun i => phase (mixedTime seen i (z i)))) /
      (Fintype.piFinset (replayDomain seen rest)).card=productMean (fun _ => μ) f := by
  classical
  apply rectangle_pushforward (replayDomain seen rest) (fun i t => phase (mixedTime seen i t)) (fun _ => μ) _ f
  intro i b
  let A := univ.filter (fun t => phase t=b)
  have memb (t) : t∈A ↔ phase t=b := by simp [A]
  have h := mixed_fiber_ratio seen rest A hr i
  have eq : rest ∩ A=rest.filter (fun t => phase t=b) := by ext; simp [A]
  rw [eq] at h
  simpa only [memb] using h.trans (rate b)

/-- In particular the held and unseen reference records together form one
ordinary independent Bernoulli endpoint-censor sample. -/
theorem mixed_coin (seen : Fin m → Option T) (rest short : Finset T) (hr : rest.Nonempty)
    (sub : short ⊆ rest) (p : ℝ≥0) (hp : p ≤ 1) (rate : (short.card:ℝ)/rest.card=(p:ℝ))
    (f : (Fin m → Bool) → ℝ) :
    (∑ z ∈ Fintype.piFinset (replayDomain seen rest),f (fun i => decide (mixedTime seen i (z i) ∈ short))) /
      (Fintype.piFinset (replayDomain seen rest)).card=productMean (fun _ => EndpointSample.sampleCoin p hp) f := by
  classical
  apply mixed_law seen rest hr (fun t => decide (t∈short)) (EndpointSample.sampleCoin p hp) _ f
  intro b
  cases b with
  | true =>
    have eq : rest.filter (fun t => decide (t∈short)=true)=short := by ext; simp; tauto
    rw [eq,rate]
    simp [EndpointSample.sampleCoin]
  | false =>
    have eq : rest.filter (fun t => decide (t∈short)=false)=rest \ short := by ext;simp
    have c := card_sdiff_add_card_eq_card sub
    have c' : ((rest \ short).card:ℝ)+short.card=rest.card := by exact_mod_cast c
    have pos : (0:ℝ)<rest.card := by exact_mod_cast card_pos.mpr hr
    have pr := (div_eq_iff pos.ne').mp rate
    rw [eq]
    have rhs : ((EndpointSample.sampleCoin p hp) false).toReal=1-(p:ℝ) := by
      change (((1-p:ℝ≥0):ℝ≥0∞).toReal)=_
      rw [ENNReal.coe_toReal,NNReal.coe_sub hp]
      rfl
    rw [rhs,div_eq_iff pos.ne'];linarith only [c',pr]

end MatchingPTAS.CausalCall
