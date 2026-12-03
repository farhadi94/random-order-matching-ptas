import MatchingPTAS.StageBuckets

/-! Two equal intervals, followed by a third test at the same fractional
rate. Each digit identifies a window of one original record. All finite
averages can be nested in chronological order. -/
noncomputable section
namespace MatchingPTAS.ClockHistory
open Finset
variable {m t : ℕ}

def pairMark (x : Fin t) : Option Bool :=
  if x.val=0 then some true else if x.val=1 then some false else none

def degreeMark (x : Fin t) : Option Bool := if x.val=0 then some false else none

def digitMean (m t : ℕ) (f : (Fin m → Fin t) → ℝ) :=
  (∑ ω∈Fintype.piFinset (fun _ : Fin m => (univ : Finset (Fin t))),f ω) /
    (Fintype.piFinset (fun _ : Fin m => (univ : Finset (Fin t)))).card

theorem digits_nonempty (pos : 0<t) : (univ : Finset (Fin t)).Nonempty :=
  ⟨⟨0,pos⟩,mem_univ _⟩

theorem digit_rates (big : 2≤t) :
    let U : Finset (Fin t) := univ
    let w := ((1/(t:ℚ):ℚ):ℝ)*U.card
    ((U.filter (fun x => pairMark x=some true)).card:ℝ)=w ∧
    ((U.filter (fun x => pairMark x=some false)).card:ℝ)=w ∧
    (U.filter (fun x => degreeMark x=some true)).card=0 ∧
    ((U.filter (fun x => degreeMark x=some false)).card:ℝ)=w := by
  intro U w
  let zero : Fin t := ⟨0,by omega⟩
  let one : Fin t := ⟨1,by omega⟩
  have wp : w=1 := by
    have pos : (t:ℝ)≠0 := by exact_mod_cast (show t≠0 by omega)
    simp [w,U,pos]
  have pair0 : U.filter (fun x => pairMark x=some true)={zero} := by
    ext x;simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,mem_singleton,Fin.ext_iff]
    by_cases z : x.val=0 <;> by_cases o : x.val=1 <;> simp [pairMark,zero,z,o]
  have pair1 : U.filter (fun x => pairMark x=some false)={one} := by
    ext x;simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,mem_singleton,Fin.ext_iff]
    by_cases z : x.val=0 <;> by_cases o : x.val=1 <;> simp_all [pairMark,one]
  have no : U.filter (fun x => degreeMark x=some true)=∅ := by
    ext x;by_cases z : x.val=0 <;> simp [degreeMark,z]
  have hit : U.filter (fun x => degreeMark x=some false)={zero} := by
    ext x;by_cases z : x.val=0 <;> simp [U,degreeMark,zero,Fin.ext_iff,z]
  simp [pair0,pair1,no,hit,wp]

theorem digit_mono (f g : (Fin m → Fin t) → ℝ) (h : ∀ x,f x≤g x) :
    digitMean m t f ≤ digitMean m t g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem digit_add (f g : (Fin m → Fin t) → ℝ) :
    digitMean m t (fun x => f x+g x) = digitMean m t f+digitMean m t g := by
  simp only [digitMean,Finset.sum_add_distrib,add_div]

theorem digit_const (pos : 0<t) (c : ℝ) : digitMean m t (fun _ => c)=c := by
  have nonempty := Fintype.piFinset_nonempty.mpr (fun _ : Fin m => digits_nonempty pos)
  have cp : ((Fintype.piFinset (fun _ : Fin m => (univ : Finset (Fin t)))).card:ℝ)≠0 :=
    by exact_mod_cast nonempty.card_pos.ne'
  unfold digitMean
  rw [sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ cp

end MatchingPTAS.ClockHistory
