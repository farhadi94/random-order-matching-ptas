import MatchingPTAS.CausalPhaseDigits
import MatchingPTAS.CausalWindowMarking

/-! All original records, including records outside the input of a
particular test, retain their dates throughout the three training windows.
The same proof covers reference replay on already stored labels. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset ClockHistory Concentration Resources
open scoped Classical
variable {A : Type} [DecidableEq A] {m : ℕ}

structure StageDates (A : Type) where
  replay : List A
  first : Finset A
  second : Finset A
  third : Finset A
  rest : Finset A

def boolDates (ids : A→Fin m) (old : List A) (U : Finset A) (a b c : Fin m→Bool) : StageDates A :=
  let R:=markedSubset ids U a
  let J:=markedSubset ids (U \ R) b
  let Z:=markedSubset ids ((U \ R) \ J) c
  ⟨(old.filter (fun x=>a (ids x))).reverse,R,J,Z,((U \ R) \ J) \ Z⟩

def stageDates (ids : A→Fin m) (old : List A) (U : Finset A) (z d : Fin m→Option Bool) : StageDates A :=
  let R:=U.filter (fun x=>z (ids x)=some true)
  let J:=U.filter (fun x=>z (ids x)=some false)
  let Z:=(((U \ R) \ J).filter (fun x=>d (ids x)=some false))
  ⟨(old.filter (fun x=>decide (z (ids x)=some true))).reverse,R,J,Z,((U \ R) \ J) \ Z⟩

theorem stage_sets (ids : A→Fin m) (old : List A) (U : Finset A) (a b c : Fin m→Bool) :
    boolDates ids old U a b c=stageDates ids old U (fun i=>firstPhase (a i) (b i)) (fun i=>if c i then some false else none) := by
  let F:=fun i=>firstPhase (a i) (b i)
  have first (i) : decide (F i=some true)=a i:=by cases h : a i <;> cases h' : b i <;> simp [F,firstPhase,h,h']
  have second (i) : F i=some false ↔ a i=false ∧ b i=true:=by cases h : a i <;> cases h' : b i <;> simp [F,firstPhase,h,h']
  have r : markedSubset ids U a=U.filter (fun x=>F (ids x)=some true):=by
    ext x;simp [markedSubset,←first (ids x)]
  have s : markedSubset ids (U \ markedSubset ids U a) b=U.filter (fun x=>F (ids x)=some false):=by
    ext x;simp only [markedSubset,mem_filter,mem_sdiff,second]
    by_cases h : x∈U <;> cases a (ids x) <;> simp [h]
  let S:=(U \ U.filter (fun x=>F (ids x)=some true)) \ U.filter (fun x=>F (ids x)=some false)
  have d : markedSubset ids S c=S.filter (fun x=>(if c (ids x) then some false else none)=some false):=by
    ext x;cases h : c (ids x) <;> simp [markedSubset,h]
  unfold boolDates stageDates
  change _=StageDates.mk ((old.filter (fun x=>decide (F (ids x)=some true))).reverse) _ _ _ _
  simp only [first]
  rw [s,r,d]

theorem three_physical_dates (ids : A→Fin m) (old : List A) (U : Finset A) (t : ℕ) (ht : 2≤t)
    (f : StageDates A→ℝ) :
    let p:=(1:ℚ)/t
    let q:=(1:ℚ)/((t:ℚ)-1)
    productMean (fun _ : Fin m=>Resources.coin p) (fun a=>
      productMean (fun _ : Fin m=>Resources.coin q) (fun b=>
        productMean (fun _ : Fin m=>Resources.coin p) (fun c=>f (boolDates ids old U a b c))))=
    digitMean m t (fun pair=>digitMean m t (fun degree=>f (stageDates ids old U
      (fun i=>pairMark (pair i)) (fun i=>degreeMark (degree i))))) := by
  intro p q
  simp_rw [stage_sets]
  let inner (z : Fin m→Option Bool):=productMean (fun _ : Fin m=>Resources.coin p)
    (fun c=>f (stageDates ids old U z (fun i=>if c i then some false else none)))
  rw [show productMean (fun _ : Fin m=>Resources.coin p) (fun a=>productMean (fun _ : Fin m=>Resources.coin q)
       (fun b=>inner (fun i=>firstPhase (a i) (b i))))=_
       from pair_windows_are_digits m t ht inner]
  congr 1;funext z
  exact degree_window_is_digit m t ht (fun d=>f (stageDates ids old U (fun i=>pairMark (z i)) d))

end MatchingPTAS.CausalCall
