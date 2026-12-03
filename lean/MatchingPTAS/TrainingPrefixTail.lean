import MatchingPTAS.TrainingPrefixMoment
import MatchingPTAS.TrainingTape

/-! A tail bound for the number of original records seen between the current
stage and the fixed end of training. The set of records being counted can be
chosen from the history up to the current stage. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open Finset ClockHistory
open scoped Classical
variable (X : TrainingTest n m)

def slots (t k : ℕ) := univ.filter (fun x : Fin t => x.val < k)

theorem card_slots (t k : ℕ) : (slots t k).card≤k := by
  have sub : (slots t k).image Fin.val⊆range k := by
    intro e he;obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_range.mpr (mem_filter.mp hx).2
  simpa only [Finset.card_image_of_injective _ Fin.val_injective,card_range] using Finset.card_le_card sub

def visits (A : Finset (Fin m)) : (l i : ℕ) → X.Tape l i → ℕ
  | 0,_,_ => 0
  | l+1,i,(w,z,tail) => digitCount A (slots (X.digits i) 2) w + digitCount A (slots (X.digits i) 1) z +
    visits A l (i+1) tail

def futureRates : ℕ → ℕ → ℝ
  | 0,_ => 0
  | l+1,i => 3/(X.digits i:ℝ)+futureRates l (i+1)

theorem tape_smul (l i : ℕ) (c : ℝ) (f : X.Tape l i → ℝ) :
    X.tapeMean l i (fun ω => c*f ω)=c*X.tapeMean l i f := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih => simp only [tapeMean,ih,digit_smul]

theorem tape_mono (l i : ℕ) (f g : X.Tape l i → ℝ) (h : ∀ ω,f ω≤g ω) :
    X.tapeMean l i f≤X.tapeMean l i g := by
  induction l generalizing i with
  | zero => exact h ()
  | succ l ih =>
    apply digit_mono;intro w;apply digit_mono;intro z
    exact ih (i+1) _ _ (fun v => h (w,z,v))

private theorem digit_right (c : ℝ) (g : (Fin m → Fin t) → ℝ) :
    digitMean m t (fun w => g w*c)=digitMean m t g*c := by
  simpa only [mul_comm c] using digit_smul c g

theorem visits_moment (A : Finset (Fin m)) (l i : ℕ) (positive : ∀ j,i≤j → j < i+l → 0 < X.digits j) :
    X.tapeMean l i (fun ω => (2:ℝ)^X.visits A l i ω) ≤ Real.exp (A.card*X.futureRates l i) := by
  induction l generalizing i with
  | zero => simp [tapeMean,visits,futureRates]
  | succ l ih =>
    let t := X.digits i
    let a := fun w => (2:ℝ)^digitCount A (slots t 2) w
    let b := fun z => (2:ℝ)^digitCount A (slots t 1) z
    let μ := X.tapeMean l (i+1) (fun v => (2:ℝ)^X.visits A l (i+1) v)
    have pos : 0 < t := positive i le_rfl (by omega)
    have rest := ih (i+1) (fun j hj hk => positive j (by omega) (by omega))
    have exactM : X.tapeMean (l+1) i (fun ω => (2:ℝ)^X.visits A (l+1) i ω)=
        digitMean m t a*(digitMean m t b*μ) := by
      simp only [tapeMean,visits,pow_add,tape_smul]
      change digitMean m t (fun w => digitMean m t (fun z => a w*b z*μ))=_
      simp_rw [mul_assoc,digit_smul,digit_right]
    have bound (k : ℕ) :
        digitMean m t (fun w => (2:ℝ)^digitCount A (slots t k) w) ≤ Real.exp (A.card*((k:ℝ)/t)) := by
      apply (moment_bound pos A (slots t k)).trans
      apply Real.exp_le_exp.mpr;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast card_slots t k
    have mulNN (f : (Fin m → Fin t) → ℝ) (nn : ∀ w,0≤f w) : 0≤digitMean m t f :=
      (digit_const pos 0) ▸ digit_mono (fun _ => 0) f nn
    have μpos : 0≤μ := by
      have low := X.tape_mono l (i+1) (fun _ => 0) (fun v => (2:ℝ)^X.visits A l (i+1) v) (by intro v;positivity)
      rwa [X.tape_const l (i+1) 0 (fun j hj hk => positive j (by omega) (by omega))] at low
    rw [exactM]
    apply (mul_le_mul (bound 2) (mul_le_mul (bound 1) rest μpos (Real.exp_pos _).le)
      (mul_nonneg (mulNN b (by intro z;dsimp [b];positivity)) μpos) (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add,← Real.exp_add];congr 1
    simp only [futureRates];norm_num;dsimp [t];ring

theorem future_prefix_tail (A : Finset (Fin m)) (l i L : ℕ) (slack : ℝ)
    (positive : ∀ j,i≤j → j < i+l → 0 < X.digits j)
    (threshold : 2*A.card*X.futureRates l i+slack≤L) :
    X.tapeMean l i (fun ω => if L≤X.visits A l i ω then 1 else 0) ≤ Real.exp (-slack/2) := by
  have mark := X.tape_mono l i (fun ω => (2:ℝ)^L*(if L≤X.visits A l i ω then 1 else 0))
    (fun ω => (2:ℝ)^X.visits A l i ω) (fun ω => by
      split_ifs with h
      · simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
      · simp)
  rw [tape_smul] at mark
  have H := mark.trans (X.visits_moment A l i positive)
  have log2 : (1:ℝ)/2≤Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh ⊢;linarith
  calc
    _ ≤ Real.exp (A.card*X.futureRates l i)/(2:ℝ)^L :=
      (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using H)
    _ = Real.exp (A.card*X.futureRates l i-L*Real.log 2) := by rw [Real.exp_sub,Real.exp_nat_mul (Real.log 2) L,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [threshold,mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) L)])

end MatchingPTAS.SamplingDriver.TrainingTest
