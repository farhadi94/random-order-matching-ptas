import MatchingPTAS.CausalPriceSchedule
import MatchingPTAS.CausalTunedRisk
import MatchingPTAS.SamplingTunedIncrement

/-! The finite physical ticket column and its chronology use the same
integer stages, dyadic dates and cumulative rates as the comparison law. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset Acquisition OuterCut PriceRound Concentration
open scoped NNReal
private theorem group_coords {O I W : ℕ} {τ : ℚ} (o : Fin O) (i : Fin (I+1)) :
    (coords (ProgramRecipe.first (W:=W) (τ:=τ) o i)).1=o ∧ (coords (ProgramRecipe.first (W:=W) (τ:=τ) o i)).2.1=i := by
  let z : Fin (priceSlots W τ):=⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
  let p : Test W (τ:ℝ):=finProdFinEquiv.symm z
  have code : priceID p=z:=Equiv.apply_symm_apply finProdFinEquiv z
  have idx : ProgramRecipe.first (W:=W) (τ:=τ) o i=slotID o i (priceID p):=by rw [code];rfl
  rw [idx,coords_slot];exact ⟨rfl,rfl⟩

set_option maxHeartbeats 950000 in
theorem tuned_clock {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) (unit : Record n→ℕ) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    let Y:=t.innerAt I o i
    let A:=Y.design
    let N:=A.stages n
    let digits:=fun l=>dyadicCutoff A.par.exponent (A.level n l)
    g=ProgramRecipe.first o i.succ ∧
    a.schedule=a.initialPart g++((trainRequests g Y.rate digits N++[(.freeze g N,.boundary)])++a.finalPart g) ∧
    c.originalRate g=Y.rate ∧ (∀l,l<N→2≤digits l) ∧ (∀l,l<N→c.referenceRate g l=1/(digits l:ℚ)) ∧
    (∀l,0≤A.size n l) ∧ N≤stageMax a.schedule ∧ (∀l,l≤N→c.prefixRates j l=∑v∈Finset.range l,A.size n v) := by
  intro a j c g Y A N digits
  have owner : g=ProgramRecipe.first o i.succ:=by
    change startSlot (priceSlots W τ) (assigned o i.val I (priceID p))=_
    rw [ProgramRecipe.assigned_eq];exact chronological_groups (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) ..
  have bare:=group_coords (W:=W) (τ:=τ) o i.succ
  have geom : a.spec g=A.physicalGeometry n Y.rate :=by
    unfold ProgramRecipe.spec;rw [owner,bare.1,bare.2];exact t.inner_geometry I n scoreDen o i
  have inv (l) : (a.spec g).inverseRate l=digits l:=geom ▸ A.physical_inverse n Y.rate l
  have eq:=a.inner_commands o i
  change a.schedule=a.initialPart _++((trainRequests _ _ _ _++_)++_) at eq
  rw [←owner] at eq
  have calendar : a.schedule=a.initialPart g++((trainRequests g Y.rate digits N++[(.freeze g N,.boundary)])++a.finalPart g):=by
    rw [funext inv,geom] at eq;exact eq
  have valid : DesignValid A ((t.innerFactor I o i+1:ℕ):ℝ) Y.slack:=(inner_valid t.weight (τ:ℝ) t.time t.grid t.duration t.priceTime t.tolerance t.tolPos
    (t.outerAt I o) (t.innerFactor I o i)).2.2.2.2
  have ge:=A.geometry n ((by norm_num: (1:ℚ)≤2).trans valid.base) valid.rho valid.exponent
  refine ⟨owner,calendar,?_,?_,?_,?_,?_,?_⟩
  · change (a.spec g).initial=Y.rate;rw [geom];rfl
  · intro l _
    have pow : (2:ℚ)^A.par.exponent≤A.degree n l:=by
      change _≤(A.B*A.rho^_)^_
      apply pow_le_pow_left₀ (by norm_num)
      exact valid.base.trans (le_mul_of_one_le_right (by linarith only [valid.base]) (one_le_pow₀ valid.rho.le))
    have bound : 2^A.par.exponent ≤ ⌈A.degree n l⌉₊ :=by
      exact_mod_cast pow.trans (Nat.le_ceil (A.degree n l))
    have lev : 2^A.par.exponent≤A.level n l:=by
      change _≤2*⌈A.degree n l⌉₊;omega
    have one : 1≤Nat.log (2^A.par.exponent) (A.level n l):=
      Nat.le_log_of_pow_le (Nat.one_lt_pow valid.exponent.ne' (by decide)) (by simpa using lev)
    exact (show 2^1≤2^Nat.log (2^A.par.exponent) (A.level n l) from Nat.pow_le_pow_right (by decide) one)
  · intro l _;change (a.spec g).fraction l=_;rw [Geometry.fraction,inv]
  · intro l
    unfold Design.size physicalSize
    exact mul_nonneg (div_nonneg valid.amount.le (zero_le_one.trans (ge.1 0))) (pow_nonneg (zero_le_one.trans valid.ratio.le) _)
  · apply window_bounded a.schedule (.freeze g N)
    rw [calendar];simp
  · intro l active
    change (a.spec g).prefix (min l (a.spec g).stages)=_
    rw [geom,min_eq_left (show l≤(A.physicalGeometry n Y.rate).stages from active)]
    exact Finset.sum_congr rfl (fun v hv=>A.physical_size n Y.rate v (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hv)) active)
      ((by norm_num : (1:ℚ)≤2).trans valid.base) valid.rho valid.exponent)

end MatchingPTAS.CausalCall
