import MatchingPTAS.ResourceGuardGrid
import MatchingPTAS.ResourceFinalBounds

/-! # The common public grid for all geometric local scores

With Bernoulli rate 1/t the support factor a^D is one. Only the fixed
coefficient denominator and the denominator of the stage increment survive.
-/
namespace MatchingPTAS.Resources
open LocalPatterns
variable {n k cap b : ℕ}

def physicalNumerator (g : ScoreKernel) (t : ℕ) (rows : List (Record n)) (v : Fin n) (answer : Finset (Edge n)→Bool) :=
  let lookup := fun j=>if h : j<g.support+1 then g.polynomialValues[j] else 0
  let localRows:=readView (rows.map Record.edge).dedup v g.radius
  stageCounter localRows.get (tableCoeff lookup (fun T=>if answer T then 1 else 0) g.inner) g.support g.common 1 t

/-- This identity uses the actual integer numerator accumulated by tuple
enumeration. No ideal or exact estimator is substituted for it. -/
theorem physical_score_grid (g : ScoreKernel) (t : ℕ) (inc : ℚ) (rows : List (Record n)) (v : Fin n)
    (answer : Finset (Edge n)→Bool) (Δ : ℕ) (pd : 0<Δ) (common : 0<g.common) (pos : 0<t)
    (divides : inc.den*g.common ∣ Δ) :
    let z:=physicalNumerator g t rows v answer
    let g':= {g with a:=1,d:=t,candidate:=1/(t:ℚ),increment:=inc}
    OnGrid Δ (inc.num.natAbs*z.natAbs*t*Δ) (g'.integerScore v rows answer) := by
  intro z g'
  obtain ⟨q,hq⟩:=divides
  have den : 0 < inc.den*g.common := Nat.mul_pos inc.den_pos common
  have qpos : 0<q := by
    by_contra! h
    have zq : q=0 := by omega
    rw [hq,zq,Nat.mul_zero] at pd
    omega
  have qle : q≤Δ := by rw [hq];simpa using Nat.mul_le_mul_right q den
  refine ⟨inc.num*z*(t:ℤ)*q,?_,?_⟩
  · change inc*((((z:ℚ)/((g.common:ℚ)*(1:ℚ)^g.support)))/(1/(t:ℚ)))=_
    conv_lhs => rw [←inc.num_div_den]
    rw [hq]
    push_cast
    field_simp [Nat.ne_of_gt common,Nat.ne_of_gt pos,Nat.ne_of_gt qpos] <;> ring
  · simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Nat.mul_le_mul_left (inc.num.natAbs*z.natAbs*t) qle

def gridFactors (g : Fin k→Geometry) (ker : Fin k→ScoreKernel) (group : Fin k→Fin k) :=
  (List.finRange k).flatMap (fun j=>(List.range (g (group j)).stages).map
    (fun i=>((g (group j)).size i).den*(ker j).common))

theorem factor_mem (g : Fin k→Geometry) (ker : Fin k→ScoreKernel) (group : Fin k→Fin k)
    (j : Fin k) (i : ℕ) (before : i<(g (group j)).stages) :
    ((g (group j)).size i).den*(ker j).common ∈ gridFactors g ker group :=
  List.mem_flatMap.mpr ⟨j,by simp,List.mem_map.mpr ⟨i,List.mem_range.mpr before,rfl⟩⟩

theorem factor_dvd {ds : List ℕ} {d : ℕ} (h : d∈ds) : d∣ds.prod := by
  induction ds with
  | nil=>simp at h
  | cons x xs ih=>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl|hr
    · exact dvd_mul_right ..
    · exact dvd_mul_of_dvd_right (ih hr) x

theorem product_width (factors : List ℕ) (L : ℕ) (each : ∀d∈factors,0<d ∧ d≤2^L) :
    0<factors.prod ∧ factors.prod≤2^(L*factors.length) := by
  induction factors with
  | nil=>simp
  | cons x xs ih=>
    have a:=each x (by simp);have e:=ih (fun d h=>each d (by simp [h]))
    simp only [List.prod_cons,List.length_cons,mul_add,mul_one,pow_add]
    exact ⟨Nat.mul_pos a.1 e.1,(Nat.mul_le_mul a.2 e.2).trans_eq (Nat.mul_comm ..)⟩

theorem gridFactors_length (g : Fin k→Geometry) (ker : Fin k→ScoreKernel) (group : Fin k→Fin k)
    (B : ℕ) (stages : ∀j,(g (group j)).stages≤B) : (gridFactors g ker group).length≤k*B := by
  have aux (js : List (Fin k)) : (js.flatMap (fun j=>(List.range (g (group j)).stages).map
    (fun i=>((g (group j)).size i).den*(ker j).common))).length≤js.length*B := by
    induction js with
    | nil=>simp
    | cons j js ih=>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (stages j) ih).trans_eq (Nat.add_comm ..)
  simpa [gridFactors] using aux (List.finRange k)

end MatchingPTAS.Resources
