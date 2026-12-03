import MatchingPTAS.ResourcePhysicalQuotas
import MatchingPTAS.QuotaSequence

/-! # Equality of the implemented finite-binomial processor and the independent-mark transcript -/
namespace MatchingPTAS.Resources
open Finset PrefixOrders

noncomputable def finiteWindows {A σ : Type} (process : σ→List A→σ) (finish : σ→List A→ℝ) :
    List (σ→ℚ)→σ→List A→ℝ
  | [],s,xs=>finish s xs
  | p::rates,s,xs=>∑m : Fin (xs.length+1), ((quotaDraw (p s) xs.length) m).toReal *
      finiteWindows process finish rates (process s (xs.take m.val)) (xs.drop m.val)

theorem finiteWindows_eq {A σ : Type} (process : σ→List A→σ) (finish : σ→List A→ℝ)
    (rates : List (σ→ℚ)) (ok : ∀p∈rates,∀s,0≤p s ∧ p s≤1) (s : σ) (xs : List A) :
    finiteWindows process finish rates s xs =
      windowRun process finish (rates.map (fun p s=>(p s:ℝ))) s xs := by
  induction rates generalizing s xs with
  | nil=>rfl
  | cons p rates ih=>
    have tail := fun q hq=>ok q (List.mem_cons_of_mem _ hq)
    have good := ok p List.mem_cons_self s
    simp only [finiteWindows,List.map_cons,windowRun]
    simp_rw [ih tail]
    exact quota_draw_mean (p s) good.1 good.2 xs.length (fun k=>
      windowRun process finish (rates.map (fun p s=>(p s:ℝ))) (process s (xs.take k)) (xs.drop k))

/-- Works for the actual program's randomized processing, by using its payload
PMF as the processed state. The world of future mark bits is used on the
right-hand side only in the proof. -/
theorem finiteWindows_marked {A σ : Type} [DecidableEq A] (process : σ→List A→σ) (finish : σ→List A→ℝ)
    (rates : List (σ→ℚ)) (ok : ∀p∈rates,∀s,0≤p s ∧ p s≤1) (s : σ) (S : Finset A) :
    orderMean S (finiteWindows process finish rates s) =
      markedRun process finish (rates.map (fun p s=>(p s:ℝ))) s S := by
  have same := funext (fun q=>finiteWindows_eq process finish rates ok s q)
  rw [same,window_run_law]

variable {n : ℕ} {J A : Type}

noncomputable def physicalBlock (pr : QuotaProgram n J A) (s : List J×PMF A) (xs : List (Record n)) :
    List J×PMF A :=
  match s.1 with
  | []=>([],s.2)
  | j::tail=>(tail,xs.foldl (fun p x=>p.bind (fun old=>pr.offer (some j) old x)) (s.2.bind (pr.enter j)))

noncomputable def physicalTail (pr : QuotaProgram n J A) (s : List J×PMF A) (xs : List (Record n)) : PMF (Finset (Edge n)) :=
  (xs.foldl (fun p x=>p.bind (fun old=>pr.offer none old x)) s.2).bind pr.finish

def requestFraction (p : Request) : ℚ := match p with | .boundary=>0 | .random q=>clippedChance q
theorem requestFraction_unit (p : Request) : 0≤requestFraction p ∧ requestFraction p≤1 := by
  cases p with
  | boundary=>simp [requestFraction]
  | random q=>exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left ..⟩

/-- The complete sequence of clipped rational window fractions uses the
very same physical dense-label updates, previous-rule votes, and local score
evaluator in both probabilistic descriptions. The suffix is processed and
the weighted archive actually decoded before evaluating the chosen statistic. -/
theorem physical_window_sequence (pr : QuotaProgram n J A) (qs : List (J×Request))
    (pay : PMF (Finset (Edge n))→ℝ) (S : Finset (Record n)) :
    let rates : List ((List J×PMF A)→ℚ) := qs.map (fun z _=>requestFraction z.2)
    let initial := (qs.map Prod.fst,pr.start)
    let finish := fun s xs=>pay (physicalTail pr s xs)
    orderMean S (finiteWindows (physicalBlock pr) finish rates initial)=
      markedRun (physicalBlock pr) finish (rates.map (fun p s=>(p s:ℝ))) initial S := by
  apply finiteWindows_marked
  intro p hp s
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  exact requestFraction_unit _

end MatchingPTAS.Resources
