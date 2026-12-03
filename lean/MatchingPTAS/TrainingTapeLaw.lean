import MatchingPTAS.TrainingTape

/-! The recursive uniform averages are the ordinary uniform measure on the
finite set of complete tapes. This connects the history proof to finite
failure probabilities and the post-training suffix-coin law. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open Finset ClockHistory
open scoped Classical

private def uniformMean {α : Type*} [Fintype α] (f : α → ℝ) :=
  (∑ x,f x)/(Fintype.card α:ℝ)

private theorem uniform_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    uniformMean f = uniformMean (fun x => uniformMean (fun y => f (x,y))) := by
  simp only [uniformMean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  ring

private theorem digit_uniform (f : (Fin m → Fin t) → ℝ) : digitMean m t f=uniformMean f := by
  have full : Fintype.piFinset (fun _ : Fin m => (univ : Finset (Fin t)))=univ := by ext;simp
  simp only [digitMean,full,card_univ,uniformMean]

private theorem uniform_unit (g : Unit → ℝ) : g ()=uniformMean g := by
  simp [uniformMean]

variable (X : TrainingTest n m)

noncomputable def tapeFintype : (l i : ℕ) → Fintype (X.Tape l i)
  | 0,_ => inferInstanceAs (Fintype Unit)
  | l+1,i =>
    letI := tapeFintype l (i+1)
    inferInstanceAs (Fintype ((Fin m → Fin (X.digits i)) × (Fin m → Fin (X.digits i)) × X.Tape l (i+1)))

theorem tape_uniform (l i : ℕ) (f : X.Tape l i → ℝ) :
    letI := X.tapeFintype l i
    X.tapeMean l i f=(∑ ω,f ω)/(Fintype.card (X.Tape l i):ℝ) := by
  induction l generalizing i with
  | zero => exact uniform_unit (fun x : Unit => f x)
  | succ l ih =>
    letI := X.tapeFintype l (i+1)
    let t := X.digits i
    change digitMean m t (fun w => digitMean m t (fun z => X.tapeMean l (i+1) (fun tail => f (w,z,tail)))) =
      @uniformMean ((Fin m → Fin t) × (Fin m → Fin t) × X.Tape l (i+1)) _ f
    let g : (Fin m → Fin t) × (Fin m → Fin t) × X.Tape l (i+1) → ℝ := f
    refine Eq.trans ?_ (uniform_prod g).symm
    rw [digit_uniform]
    apply congrArg uniformMean
    funext w
    refine Eq.trans ?_ (uniform_prod (fun z => g (w,z))).symm
    rw [digit_uniform]
    apply congrArg uniformMean
    funext z
    exact ih (i+1) (fun tail => g (w,z,tail))

theorem event_card (l i : ℕ) (bad : X.Tape l i → Prop) [DecidablePred bad] :
    letI := X.tapeFintype l i
    X.tapeMean l i (fun ω => if bad ω then 1 else 0) =
      ((univ.filter bad).card:ℝ)/(Fintype.card (X.Tape l i):ℝ) := by
  letI := X.tapeFintype l i
  rw [X.tape_uniform]
  rw [← Finset.sum_filter];simp

end MatchingPTAS.SamplingDriver.TrainingTest
