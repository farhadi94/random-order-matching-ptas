import MatchingPTAS.ResourceCoefficients
import MatchingPTAS.ResourcePrecision

/-! # The bounded-width counter computes the actual inverse-probability score

One array slot is one observed physical edge. Unseen edges are not enumerated.
The cap D and the denominator C of all signed coefficients are fixed in advance.
The only returned stage accumulator is an integer with a polynomial magnitude.
-/
namespace MatchingPTAS.Resources
open LocalPatterns
variable {E : Type*} [DecidableEq E]

private theorem sum_array_powerset {m : ℕ} (label : Fin m→E) (inj : Function.Injective label)
    (f : Finset E → ℚ) :
    ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset, f (s.image label) =
    ∑ Q ∈ (Finset.univ.image label).powerset, f Q := by
  classical
  apply Finset.sum_bij (fun s _ => s.image label)
  · intro s hs; exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ _))
  · intro x _ y _ eq; exact Finset.image_injective inj eq
  · intro Q hQ
    let s := Finset.univ.filter (fun i => label i∈Q)
    refine ⟨s,Finset.mem_powerset.mpr (Finset.subset_univ _),?_⟩
    ext e; constructor
    · rintro h; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_filter.mp hi).2
    · intro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_powerset.mp hQ) he)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  · intros; rfl

/-- For a physical coefficient known to be an integer multiple of 1/C, its
scaled integer is obtained by exact rational multiplication and floor. -/
def encoded (C : ℕ) (c : ℚ) : ℤ := ⌊c*C⌋

theorem encoded_spec {c : ℚ} {C A : ℕ} (pC : 0<C) (enc : ∃z : ℤ,c=z/(C:ℚ) ∧ |z|≤A) :
    c=(encoded C c:ℚ)/C ∧ |encoded C c|≤A := by
  obtain ⟨z,rfl,h⟩ := enc
  have e : encoded C ((z:ℚ)/C)=z := by
    unfold encoded;rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr pC.ne')];simp
  rw [e]; exact ⟨rfl,h⟩

/-- Every stage scans only the m^k possible index tuples for each k≤D. -/
def stageCounter {m : ℕ} (label : Fin m→E) (co : Finset E→ℚ) (D C a d : ℕ) : ℤ :=
  ∑ k∈Finset.range (D+1),patternScan m k (fun s => numerator a d D k (encoded C (co (s.image label))))

private theorem fibers {m D : ℕ} (f : Finset (Fin m)→ℚ) :
    ∑ k∈Finset.range (D+1), ∑ s∈(Finset.univ : Finset (Fin m)).powersetCard k, f s =
      ∑ s∈(Finset.univ : Finset (Fin m)).powerset.filter (fun s=>s.card≤D),f s := by
  classical
  let all := (Finset.univ : Finset (Fin m)).powerset.filter (fun s=>s.card≤D)
  have maps {s} (h : s∈all) : s.card∈Finset.range (D+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
  have bySize (k) (hk : k∈Finset.range (D+1)) : all.filter (fun s=>s.card=k) = (Finset.univ : Finset (Fin m)).powersetCard k := by
    ext s; simp [all,Finset.mem_powersetCard]
    exact fun h => h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  calc
    _ = ∑k∈Finset.range (D+1),∑s∈all.filter (fun s=>s.card=k),f s :=
      Finset.sum_congr rfl (fun k hk => congrArg (fun t => ∑i∈t,f i) (bySize k hk).symm)
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun s hs => maps hs) f

theorem stageCounter_spec {m : ℕ} (label : Fin m→E) (inj : Function.Injective label) (co : Finset E→ℚ)
    {D C A a d : ℕ} (pa : 0<a) (pd : 0<d) (pC : 0<C)
    (cert : ∀S, (S.card≤D ∨ co S=0) ∧ ∃z : ℤ,co S=z/(C:ℚ) ∧ |z|≤A) :
    (stageCounter label co D C a d:ℚ)/((C:ℚ)*(a:ℚ)^D) =
      ∑ Q∈(Finset.univ.image label).powerset,co Q / (((a:ℚ)/d)^Q.card) := by
  classical
  let f (s : Finset (Fin m)) := co (s.image label) / (((a:ℚ)/d)^s.card)
  have convertK (k) (hk : k∈Finset.range (D+1)) :
      ((patternScan m k (fun s => numerator a d D k (encoded C (co (s.image label))))):ℚ)/((C:ℚ)*(a:ℚ)^D)
      = ∑s∈(Finset.univ : Finset (Fin m)).powersetCard k,f s := by
    rw [patternScan_eq,Int.cast_sum,Finset.sum_div];apply Finset.sum_congr rfl
    intro s hs
    have h := numerator_exact (j:=k) pa pd pC (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (encoded C (co (s.image label)))
    rw [← (encoded_spec pC (cert _).2).1] at h
    simpa [f,(Finset.mem_powersetCard.mp hs).2] using h
  unfold stageCounter;rw [Int.cast_sum,Finset.sum_div,Finset.sum_congr rfl convertK,fibers]
  let whole := (Finset.univ : Finset (Fin m)).powerset
  have extend : (∑ s∈whole.filter (fun s=>s.card≤D),f s) = ∑s∈whole,f s := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro s hs hsmall
    have hbig : D<s.card := Nat.lt_of_not_ge (fun h => hsmall (Finset.mem_filter.mpr ⟨hs,h⟩))
    have im : (s.image label).card=s.card := Finset.card_image_of_injective s inj
    have hz := (cert (s.image label)).1.resolve_left (by omega)
    simp [f,hz]
  rw [extend,← sum_array_powerset label inj]; apply Finset.sum_congr rfl
  intro s _;simp [f,Finset.card_image_of_injective s inj]

theorem stageCounter_bound {m : ℕ} (label : Fin m→E) (co : Finset E→ℚ)
    {D C A a d : ℕ} (pC : 0<C) (ad : a≤d)
    (enc : ∀S,∃z : ℤ,co S=z/(C:ℚ) ∧ |z|≤A) :
    |stageCounter label co D C a d| ≤ (D+1:ℕ)*((m+1:ℤ)^D*((A:ℤ)*(d:ℤ)^D)) := by
  classical
  let H := (A:ℤ)*(d:ℤ)^D
  have nonneg : 0≤H := by dsimp [H];positivity
  have hk (k : ℕ) (lim : k≤D) :
      |patternScan m k (fun s => numerator a d D k (encoded C (co (s.image label))))| ≤
        (m+1:ℤ)^D*H := by
    let term (s : Finset (Fin m)) := numerator a d D k (encoded C (co (s.image label)))
    have term_bound (s : Finset (Fin m)) : |term s|≤H := (numerator_abs ad lim _).trans
      (mul_le_mul_of_nonneg_right (encoded_spec pC (enc _)).2 (by positivity))
    let read (z : Fin (m^k)) := let t := (finFunctionFinEquiv.symm z : Fin k→Fin m)
                                 if StrictMono t then term (tupleSet t) else 0
    have read_bound (z) : |read z| ≤ H := by
      unfold read;dsimp only;split
      · exact term_bound _
      · simpa using nonneg
    have total := scan_bound read H read_bound (m^k) le_rfl 0
    have codes : m^k≤(m+1)^D := (Nat.pow_le_pow_left (Nat.le_succ m) k).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) lim)
    have codes' : ((m^k:ℕ):ℤ) ≤ (m+1:ℤ)^D := by exact_mod_cast codes
    have eq : patternScan m k term = scan read (m^k) le_rfl 0 := by
      apply congrArg (fun F : Fin (m^k) → ℤ => scan F (m^k) le_rfl 0)
      funext z; by_cases h : StrictMono (finFunctionFinEquiv.symm z : Fin k → Fin m) <;> simp [read,h]
    change |patternScan m k term| ≤ _
    rw [eq]
    exact (by simpa only [abs_zero,zero_add] using total : |scan read (m^k) le_rfl 0| ≤ (m^k:ℕ)*H).trans
      (mul_le_mul_of_nonneg_right codes' nonneg)
  unfold stageCounter
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _k∈Finset.range (D+1),(m+1:ℤ)^D*H := Finset.sum_le_sum
      (fun k h => hk k (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
    _ = _ := by simp [H]

/-- Applied to the graph estimator itself: its parameters are uniform across
all graph sizes and all Boolean rooted local rules. -/
theorem squared_stage_counter (P : Polynomial ℚ) (K : ℕ) :
    ∃D C A : ℕ,0<C ∧ ∀ {n m : ℕ} (label : Fin m→Edge n) (_inj : Function.Injective label)
      (f : Finset (Edge n)→ℚ) (_boolean : ∀Q,f Q=0 ∨ f Q=1) {a d : ℕ},0<a → 0<d → a≤d →
      let co := coeff (fun S => rawScore P f K S ^ 2)
      ((stageCounter label co D C a d : ℚ)/((C:ℚ)*(a:ℚ)^D) =
        ∑Q∈(Finset.univ.image label).powerset,co Q/(((a:ℚ)/d)^Q.card)) ∧
      |stageCounter label co D C a d| ≤ (D+1:ℕ)*((m+1:ℤ)^D*((A:ℤ)*(d:ℤ)^D)) := by
  obtain ⟨D,C,A,pC,enc⟩ := squared_coefficient_precision P K
  exact ⟨D,C,A,pC,fun label inj f hb _ _ pa pd ad => ⟨stageCounter_spec label inj _
    pa pd pC (enc f hb),stageCounter_bound label _ pC ad (fun s => (enc f hb s).2)⟩⟩

end MatchingPTAS.Resources
