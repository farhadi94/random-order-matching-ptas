import MatchingPTAS.SamplingConditionalCoins
import MatchingPTAS.SamplingHistoryUnion
import MatchingPTAS.ClockHistory

/-! # Simultaneous physical prefix loss at all adaptive stages

The set tested at a stage is a function of its complete earlier transcript.
Failure events at different stages can share unrevealed clocks.
-/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset Real
variable {E T I : Type*} [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]

def transcript (early : Finset T) (ω : E → T) (e : E) : Option T :=
  if ω e ∈ early then some (ω e) else none

/-- Every realized transcript has exactly the rectangle of compatible
uniform input assignments given by its revealed edges. -/
theorem transcript_fiber (early : Finset T) (ω₀ : E → T) :
    (univ.filter (fun ω : E → T => transcript early ω = transcript early ω₀)) =
      Fintype.piFinset (ClockHistory.allowed (transcript early ω₀) earlyᶜ) := by
  classical
  ext ω; simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,funext_iff]
  apply forall_congr'; intro e
  by_cases h₀ : ω₀ e ∈ early <;> by_cases h : ω e ∈ early <;> simp_all [transcript,ClockHistory.allowed]
  all_goals grind

/-- At all stages simultaneously, the conditional short-prefix count bounds
apply with only the sum of their failure probabilities. No future stage count,
or selection at any later stage, is revealed in the conditioning. -/
theorem adaptive_clock_windows (stages : Finset I) (early window : I → Finset T)
    (A : I → (E → Option T) → Finset E) (L : I → (E → Option T) → ℕ) (α t : ℝ)
    (nonempty : ∀ i ∈ stages, (early i)ᶜ.Nonempty) (win : ∀ i ∈ stages, window i ⊆ (early i)ᶜ)
    (rate : ∀ i ∈ stages, ((window i).card:ℝ)/((early i)ᶜ.card:ℝ) ≤ 2*α)
    (fresh : ∀ i ∈ stages, ∀ ω e, e ∈ A i (transcript (early i) ω) → transcript (early i) ω e = none)
    (budget : ∀ i ∈ stages, ∀ ω, 4*α*(A i (transcript (early i) ω)).card+t ≤ L i (transcript (early i) ω)) :
    let h : I → (E → T) → E → Option T := fun i => transcript (early i)
    let test := fun i hist e => if e ∈ A i hist then window i else ∅
    let bad := fun i => (univ : Finset (E → T)).filter (fun ω =>
      L i (h i ω) ≤ acceptedCount (clockBits (test i (h i ω)) ω))
    ((stages.biUnion bad).card:ℝ) ≤ (stages.card*exp (-t/2))*Fintype.card (E → T) := by
  classical
  dsimp only
  let h : I → (E → T) → E → Option T := fun i => transcript (early i)
  let test := fun i hist e => if e ∈ A i hist then window i else ∅
  let bad := fun i => (univ : Finset (E → T)).filter (fun ω =>
    L i (h i ω) ≤ acceptedCount (clockBits (test i (h i ω)) ω))
  have bound (i : I) (hi : i ∈ stages) (hist) (hh : hist ∈ (univ : Finset (E → T)).image (h i)) :
      (((bad i).filter (fun ω => h i ω = hist)).card:ℝ) ≤ exp (-t/2) * ((univ.filter (fun ω => h i ω = hist)).card:ℝ) := by
    obtain ⟨ω₀,_,rfl⟩ := mem_image.mp hh
    let h₀ := h i ω₀
    let box := ClockHistory.allowed h₀ (early i)ᶜ
    have nb (e : E) : (box e).Nonempty := by cases val : h₀ e <;> simp [box,ClockHistory.allowed,val,nonempty i hi]
    have testRate (e : E) (he : e ∈ A i h₀) : ((clockRate box (test i h₀) e:ℚ):ℝ) ≤ 2*α := by
      have z : h₀ e = none := fresh i hi ω₀ e he
      simp only [clockRate,box,ClockHistory.allowed,z,test,if_pos he,Finset.inter_eq_right.mpr (win i hi)]
      push_cast; exact rate i hi
    have ignored (e : E) (he : e ∉ A i h₀) : Disjoint (box e) (test i h₀ e) := by simp [test,he]
    have H := conditional_short_count box (test i h₀) nb (A i h₀) ignored α testRate (L i h₀) t (budget i hi ω₀)
    let pred := fun ω => L i h₀ ≤ acceptedCount (clockBits (test i h₀) ω)
    have fibers : (bad i).filter (fun ω => h i ω = h₀) = (Fintype.piFinset box).filter pred := by
      rw [show Fintype.piFinset box = (univ.filter (fun ω => h i ω=h₀)) from (transcript_fiber (early i) ω₀).symm]
      ext ω; simp only [mem_filter,mem_univ,true_and,bad,pred]
      constructor
      · rintro ⟨ha,hb⟩; exact ⟨hb,by simpa only [hb] using ha⟩
      · rintro ⟨hb,ha⟩; exact ⟨by simpa only [hb] using ha,hb⟩
    have num : (∑ ω ∈ Fintype.piFinset box, if pred ω then (1:ℚ) else 0) = ((Fintype.piFinset box).filter pred).card := by
      rw [← Finset.sum_filter]; simp
    change (((∑ ω ∈ Fintype.piFinset box, if pred ω then (1:ℚ) else 0)/(Fintype.piFinset box).card:ℚ):ℝ) ≤ _ at H
    rw [num] at H; push_cast at H
    have pos : (0:ℝ) < (Fintype.piFinset box).card := by exact_mod_cast (Fintype.piFinset_nonempty.mpr nb).card_pos
    change (((bad i).filter (fun ω => h i ω = h₀)).card:ℝ) ≤ exp (-t/2) * ((univ.filter (fun ω => h i ω = h₀)).card:ℝ)
    rw [fibers,show univ.filter (fun ω => h i ω=h₀) = Fintype.piFinset box from transcript_fiber (early i) ω₀]
    exact (div_le_iff₀ pos).mp H
  have H := adaptive_history_union stages (univ : Finset (E → T)) h bad (fun _ => exp (-t/2)) (fun i _ => subset_univ _) bound
  simpa only [sum_const,nsmul_eq_mul,card_univ] using H

end MatchingPTAS.Sampling
