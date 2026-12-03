import MatchingPTAS.CausalReplayWindow
import MatchingPTAS.ResourceCompiledLaw
import MatchingPTAS.ResourceBitCost

/-! Finite fair-word evaluation with a legal choice on timeout. -/
noncomputable section
namespace MatchingPTAS.Resources
open Concentration CausalCall
namespace CoinPlan
variable {A B : Type} {N M : ℕ}

/-- If every attempt rejects, use the valid word zero. -/
def fairAnswer (a d t : ℕ) (z : Fin t → Fin (2^wordBits d)) : Bool :=
  (draw a d (2^wordBits d) t z).getD (decide (0<a))

def fairLaw (t : ℕ) {N : ℕ} (x : CoinPlan A N) : PMF A :=
  match x with
  | .done s => .pure s
  | .request a d _ _ next =>
    (independentFields (fun _ : Fin t => PMF.uniformOfFintype (Fin (2^wordBits d)))).bind
      (fun z => fairLaw t (next (fairAnswer a d t z)))

@[simp] theorem fair_map (t : ℕ) (x : CoinPlan A N) (f : A→B) :
    fairLaw t (x.mapPlan f)=(fairLaw t x).map f := by
  induction x with
  | done => simp only [mapPlan,fairLaw,PMF.pure_map]
  | request a d h p nx ih => simp only [mapPlan,fairLaw,ih,PMF.map_bind]

@[simp] theorem fair_bump (t : ℕ) (x : CoinPlan A N) : fairLaw t x.bump=fairLaw t x := by
  induction x with
  | done => rfl
  | request a d h p nx ih => simp only [bump,fairLaw,ih]

@[simp] theorem fair_pad (t : ℕ) (x : CoinPlan A N) (k : ℕ) :
    fairLaw t (x.pad k)=fairLaw t x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pad,ih]

@[simp] theorem fair_cast (t : ℕ) (x : CoinPlan A N) (h : N=M) : fairLaw t (h ▸ x)=fairLaw t x := by cases h;rfl

@[simp] theorem fair_lift (t : ℕ) (x : CoinPlan A N) (h : N≤M) : fairLaw t (x.liftTo h)=fairLaw t x := by
  simp [liftTo]

@[simp] theorem fair_then (t : ℕ) (x : CoinPlan A N) (f : A→CoinPlan B M) :
    fairLaw t (x.thenPlan f)=(fairLaw t x).bind (fun a=>fairLaw t (f a)) := by
  induction x with
  | done => simp [thenPlan,fairLaw]
  | request a d h p nx ih => simp only [thenPlan,fairLaw,ih,PMF.bind_bind]

private theorem accepted {a d U : ℕ} (ha : a≤d) (hd : 0<d) (t : ℕ)
    (z : Fin t→Fin U) :
    let b:=(draw a d U t z).getD (decide (0<a))
    if b then 0<a else a<d := by
  induction t with
  | zero => by_cases pos : 0<a
            · simp [draw,pos]
            · simp [draw,pos]; omega
  | succ t ih =>
    by_cases e : (z 0).val<d
    · by_cases lo : (z 0).val<a <;> simp [draw,e,lo] <;> omega
    · simpa only [draw,if_neg e] using ih (fun i=>z i.succ)

private theorem legal {a d : ℕ} (ha : a≤d) (hd : 0<d) (b : Bool)
    (valid : if b then 0<a else a<d) : b ∈ (coin ((a:ℚ)/d)).support := by
  have nn : (0:ℚ)≤(a:ℚ)/d:=by positivity
  have le : (a:ℚ)/d≤1:=(div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast ha)
  have cl : clippedChance ((a:ℚ)/d)=(a:ℚ)/d:=by simp [clippedChance,nn,le]
  rw [PMF.mem_support_iff]
  intro zero
  have val:=mixed_choice ((a:ℚ)/d) (fun x=>PMF.pure x) b
  simp only [PMF.bind_pure,zero,ENNReal.toReal_zero,cl,Rat.cast_div,Rat.cast_natCast] at val
  cases b with
  | false =>
    simp [PMF.pure_apply] at val
    have : (a:ℝ)/d<1 := (div_lt_one (by exact_mod_cast hd)).mpr (by exact_mod_cast valid)
    linarith
  | true =>
    simp [PMF.pure_apply] at val
    have ad : (0:ℝ)<(a:ℝ)/d := div_pos (by exact_mod_cast valid) (by exact_mod_cast hd)
    linarith

theorem fair_support (t : ℕ) (x : CoinPlan A N) : (fairLaw t x).support ⊆ x.law.support := by
  induction x with
  | done => exact Set.Subset.rfl
  | request a d ha hd nx ih =>
    intro s hs
    obtain ⟨z,_,hz⟩:=(PMF.mem_support_bind_iff _ _ _).mp hs
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,legal ha hd _ (accepted ha hd t z),ih _ hz⟩

/-- Any success probability under the online fair-word law is at least
the mass already accepted by the finite retry calculation. -/
theorem capped_le_fair (t : ℕ) (x : CoinPlan A N) (event : A→Bool) :
    x.cappedMean t (fun a=>if event a then 1 else 0) ≤ ((fairLaw t x).map event true).toReal := by
  induction x with
  | done s => simp only [cappedMean,fairLaw,PMF.pure_map]; cases h:event s <;> simp [PMF.pure_apply]
  | request a d ha hd nx ih =>
    rw [fairLaw,PMF.map_bind,←PMF.toOuterMeasure_apply_singleton,finite_bind_event,field_mean]
    simp only [PMF.toOuterMeasure_apply_singleton]
    rw [cappedMean]
    apply product_mono
    intro z
    cases q:draw a d (2^wordBits d) t z with
    | none => exact ENNReal.toReal_nonneg
    | some b => simpa [fairAnswer,q] using ih b

end CoinPlan
end MatchingPTAS.Resources
