import MatchingPTAS.ResourceScheduledSpace
import MatchingPTAS.ResourceRelativeRates
import MatchingPTAS.ResourceExecutionCost

/-! # Parameterized resource certificate for the bounded-integer copy -/
namespace MatchingPTAS.Resources
variable {n k cap b c B : ℕ}

structure GeometryData (g : Fin k→Geometry) (s M : ℕ) where
  base : Fin k→PositiveRatio
  ratio : Fin k→PositiveRatio
  numerator : Fin k→PositiveRatio
  baseEq : ∀j,(g j).base=(base j).val
  ratioEq : ∀j,(g j).ratio=(ratio j).val
  numeratorEq : ∀j,(g j).sizeNumerator=(numerator j).val
  baseSize : ∀j,(base j).small s
  ratioSize : ∀j,(ratio j).small s
  numeratorSize : ∀j,(numerator j).small s
  initialSize : ∀j,(g j).initial.den≤2^s
  orderPos : ∀j,0<(g j).exponent
  orderSize : ∀j,(g j).exponent≤M

def programRows (g : Fin k→Geometry) (groups : List (Fin k)) :=
  groups.flatMap (fun j=>groupPlan j (g j).stages (g j).initial (g j).inverseRate)

def geometricWord (s M H Λ : ℕ) := ((s+s*(H+1)*M+1)*H+H+s+s*(H+1)*M+3)*Λ^2

theorem program_rates (code : CopyCode n k cap b) (g : Fin k→Geometry) (kern : Fin k→ScoreKernel)
    (root : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool)
    (groups : List (Fin k)) (s M H Λ : ℕ) (data : GeometryData g s M) (pΛ : 0<Λ) (stages : ∀j,(g j).stages≤H*Λ) :
    Bounds (configuredCode code g kern root) (geometricWord s M H Λ) ∧
      requestsFit (programRows g groups) (geometricWord s M H Λ) := by
  let D:=s+s*(H+1)*M+1
  let z:=fun j i=>(data.numerator j).quot ((data.base j).powProd (data.ratio j) ((g j).stages-i) (g j).exponent)
  have num (j : Fin k) (i : ℕ) := geometry_registers (g j) (data.base j) (data.ratio j) (data.numerator j) s
    (data.baseEq j) (data.ratioEq j) (data.numeratorEq j) (data.orderPos j) (data.baseSize j) (data.ratioSize j) (data.numeratorSize j) i
  have grow (j : Fin k) : s*((g j).stages+1)*(g j).exponent+1≤D*Λ := by
    have u : (g j).stages+1≤(H+1)*Λ := by nlinarith [stages j]
    have v := Nat.mul_le_mul (Nat.mul_le_mul_left s u) (data.orderSize j)
    dsimp [D];nlinarith
  have word : D*Λ≤geometricWord s M H Λ := by
    have h : Λ≤Λ^2 := by simpa [pow_two] using (Nat.mul_le_mul_left Λ pΛ)
    have l := Nat.mul_le_mul_left D h
    apply l.trans (Nat.mul_le_mul_right (Λ^2) _)
    dsimp [D];omega
  refine geometric_rate_width code g kern root groups Λ D H pΛ stages ?_ ?_ z ?_ ?_ ?_
  · intro j i;exact (num j i).2.2.2.trans (Nat.pow_le_pow_right (by decide) ((grow j).trans word))
  · intro j
    have h : s≤D*Λ := (show s≤D by dsimp [D];omega).trans (by simpa using Nat.mul_le_mul_left D pΛ)
    exact (data.initialSize j).trans (Nat.pow_le_pow_right (by decide) (h.trans word))
  · intro j i;exact (num j i).1
  · intro j i
    have h : s+s*((g j).stages+1)*(g j).exponent≤D*Λ := by
      have u : (g j).stages+1≤(H+1)*Λ := by nlinarith [stages j]
      have v := Nat.mul_le_mul (Nat.mul_le_mul_left s u) (data.orderSize j)
      dsimp [D];nlinarith
    have up:=Nat.pow_le_pow_right (by decide : 0<2) h
    exact ⟨(num j i).2.1.1.trans up,(num j i).2.1.2.trans up⟩
  · apply Nat.mul_le_mul_right (Λ^2)
    dsimp [D];omega

/-- Every inequality concerns this scheduled one-pass machine on the
same original ordered records. The bounds count persistent bits, fair
bits used before a deterministic deadline, and the global success
probability loss from that deadline. -/
theorem scheduled_resources (xs : List (Record n)) (guardWidth : ℕ) (groups : List (Fin k))
    (code : CopyCode n k cap b) (g : Fin k→Geometry) (kern : Fin k→ScoreKernel)
    (root : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (A C H Λ s M h m : ℕ)
    (data : GeometryData g s M) (stages : ∀j,(g j).stages≤H*Λ) (slots : groups.length≤k)
    (hn : 0<n) (pΛ : 0<Λ) (ids : n≤2^Λ) (edges : xs.length<n^2+1)
    (limit : cap≤A*n*Λ^C) (numerical : guardWidth≤A*Λ^2)
    (pubBits : colors.widthBound (geometricWord s M H Λ))
    (requests : treeBudget xs.length (programRows g groups).length k cap c≤2^m)
    (event : Finset (Edge n)→Bool) :
    let ss:=programRows g groups
    let actual:=geometricCopy xs.length guardWidth groups code g kern root colors.law
    let Reach:={u : actual.State // ∃ys : List (Record n), (∀r∈ys,recordBound B r) ∧ u∈(actual.read actual.start ys).support}
    let tree:=physicalTree (configuredCode code g kern root) (frameGuard guardWidth) colors ss xs
    let T:=treeBudget xs.length ss.length k cap c
    let J:=k*(4*H+2)+3
    (∃bits : ℕ, bits≤(40*(k+b+1)*(A+1)+3*(J+1)^2)*n*Λ^(C+2+2)*(B+Λ) ∧ Nonempty (Reach ↪ Fin (2^bits))) ∧
    tree.worstBits (m+h)≤T*((m+h)*geometricWord s M H Λ) ∧
      ((((actual.read actual.start xs).bind actual.finish).map event) true).toReal-(1/2:ℝ)^h ≤
        tree.cappedMean (m+h) (fun a=>if event a then 1 else 0) := by
  obtain ⟨rate,quota⟩:=program_rates code g kern root groups s M H Λ data pΛ stages
  exact ⟨geometric_space xs.length guardWidth groups code g kern root colors.law A C H Λ hn pΛ edges ids slots
    (fun j _=>stages j) limit numerical,
    full_bit_budget (configuredCode code g kern root) (frameGuard guardWidth) colors (programRows g groups)
      xs rate quota pubBits event m h requests⟩

end MatchingPTAS.Resources
