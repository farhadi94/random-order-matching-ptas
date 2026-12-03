import MatchingPTAS.ResourceScoreGrid
import MatchingPTAS.ResourceGuardLaw

/-! # A quadratic-logarithmic numerical guard for the physical geometric copy

The hypothesis on the table numerator is polynomial in the number of labels
and the inverse window rate, as shown by physical_numerator_bound. Only
the lengths of the public schedules enter the common denominator. -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

def numericalWidth (k H R Λ : ℕ) := (2*R*k*H+4*R+2)*Λ^2

theorem numerical_budget (k H R Λ : ℕ) (pΛ : 0<Λ) (Δ : ℕ)
    (step : Δ≤2^((2*R*Λ)*(k*(H*Λ)))) :
    let E:=2^(R*Λ)
    let A:=E*E*E*Δ
    let w:=numericalWidth k H R Λ
    Δ≤A ∧ Δ<2^w ∧ A<2^w ∧ E*A<2^w ∧ E<2^w := by
  intro E A w
  have ep : 0<E := by dsimp [E];positivity
  have EE : 1≤E*E*E := Nat.mul_pos (Nat.mul_pos ep ep) ep
  have lower : Δ≤A := by simpa only [one_mul,A] using Nat.mul_le_mul_right Δ EE
  have x : E*A ≤ 2^(R*Λ+R*Λ+R*Λ+R*Λ+(2*R*Λ)*(k*(H*Λ))) := by
    calc
      E*A = (E*E*E*E)*Δ := by dsimp [A];ring
      _ ≤ (E*E*E*E)*2^((2*R*Λ)*(k*(H*Λ))) := Nat.mul_le_mul_left _ step
      _ = _ := by dsimp [E];simp only [pow_add]
  have lsq : Λ≤Λ^2 := by simpa [pow_two] using Nat.mul_le_mul_left Λ pΛ
  have l := Nat.mul_le_mul_left (4*R) lsq
  have width : R*Λ+R*Λ+R*Λ+R*Λ+(2*R*Λ)*(k*(H*Λ)) < w := by dsimp [w,numericalWidth];nlinarith
  have ev : R*Λ < w := by omega
  have ya : A≤E*A := by simpa using Nat.mul_le_mul_right A ep
  have hi:=x.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) width)
  exact ⟨lower,lower.trans_lt (ya.trans_lt hi),ya.trans_lt hi,hi,Nat.pow_lt_pow_right (by decide) ev⟩

/-- A public time stamp is valid even if a sublist skips the entire rest
of its group. Positive flags, the realized graph and rows are never exposed
to the public denominator computation. -/
def allowedGeom (g : Fin k→Geometry) (B : ℕ) : Window k→Prop
  | .candidates j i=>i<(g j).stages
  | .close _ i=>i+1≤B
  | .freeze _ t=>t≤B
  | _=>True

theorem actual_permitted (code : CopyCode n k cap b) (g : Fin k→Geometry) (ker : Fin k→ScoreKernel)
    (root : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool)
    (E : ℕ) (stage : ∀j i,i<(g (code.group j)).stages → let G:=g (code.group j)
      0<(ker j).common ∧ 0<G.inverseRate i ∧ (G.size i).num.natAbs≤E ∧ G.inverseRate i≤E)
    (num : ∀j i,i<(g (code.group j)).stages → ∀ (v : Fin n) (rows : List (Record n)),rows.length≤cap →
      ∀f,(physicalNumerator (ker j) ((g (code.group j)).inverseRate i) rows v f).natAbs≤E)
    (pd : 0<(gridFactors g ker code.group).prod) (w : Window k) (allowed : allowedGeom g E w) :
    let Δ:=(gridFactors g ker code.group).prod
    Permitted (configuredCode code g ker root) Δ (E*E*E*Δ) E w := by
  intro Δ
  cases w with
  | mark | reference | degrees=>trivial
  | close | freeze=>exact allowed
  | candidates slot i=>
    intro j group s rows fit v
    change code.group j=slot at group
    have hi : i<(g (code.group j)).stages := by rw [group];exact allowed
    let G:=g (code.group j)
    let f:=root s.colors s.censors s.boxes j i rows v
    have stage:=stage j i hi
    have base:=physical_score_grid (ker j) (G.inverseRate i) (G.size i) rows v f Δ pd stage.1 stage.2.1
      (factor_dvd (factor_mem g ker code.group j i hi))
    exact base.mono (Nat.mul_le_mul_right Δ (Nat.mul_le_mul (Nat.mul_le_mul stage.2.2.1 (num j i hi v rows fit f)) stage.2.2.2))

theorem factor_budget (code : CopyCode n k cap b) (g : Fin k→Geometry) (ker : Fin k→ScoreKernel)
    (R H Λ : ℕ) (length : ∀j,(g (code.group j)).stages≤H*Λ)
    (width : ∀j i,i<(g (code.group j)).stages → let inc:=(g (code.group j)).size i
      0<(ker j).common ∧ (ker j).common≤2^(R*Λ) ∧ inc.den≤2^(R*Λ)) :
    let Δ:=(gridFactors g ker code.group).prod
    0<Δ ∧ Δ≤2^((2*R*Λ)*(k*(H*Λ))) := by
  intro Δ
  let fs:=gridFactors g ker code.group
  have fits : ∀x∈fs,0<x ∧ x≤2^(2*R*Λ) := by
    intro x hx
    obtain ⟨j,_,h⟩:=List.mem_flatMap.mp hx
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
    have v:=width j i (List.mem_range.mp hi)
    refine ⟨Nat.mul_pos (Rat.den_pos _) v.1,?_⟩
    apply (Nat.mul_le_mul v.2.2 v.2.1).trans_eq
    rw [←pow_add];congr 1;ring
  obtain ⟨pd,sz⟩:=product_width fs (2*R*Λ) fits
  exact ⟨pd,sz.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (gridFactors_length g ker code.group _ length)))⟩

end MatchingPTAS.Resources
