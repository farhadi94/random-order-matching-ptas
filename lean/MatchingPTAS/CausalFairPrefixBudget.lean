import MatchingPTAS.CausalConfiguredFair
import MatchingPTAS.ResourceFairPrefixBits

/-! A bit bound for the actual initialized quota tree and every prefix
transition, applicable when an unknown-horizon branch is retired early. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks
variable {W : ℕ} {τ : ℚ}

theorem TuningInput.fair_prefix_budget (t : TuningInput W τ) (I : ℕ) :
    ∃Z : ℕ,∀ n h Q N retries : ℕ,0<n → N≤n^2 → ∀(unit : Record n→ℕ) (xs : List (Record n)),
    xs.length≤n^2 →
    let a:=t.program I n scoreDen
    let Λ:=logBudget n h
    let cap:=t.capacity I n
    ∀plan∈(fairQuotas N retries a.schedule).support,∀before : ℕ→Option (Frame n a.K cap a.B),
    onlineBitCharge (a.code unit) (frameGuard (Q*Λ^2))
      (packedColorTree n a.seedTime (outerRowSlots a.seedTime)) a.schedule N retries plan xs before ≤
        Z*n^3*Λ^3*retries := by
  obtain ⟨s,M,H,geom⟩:=t.geometry_constants I scoreDen
  let a₀:=t.program I 0 scoreDen
  let J:=a₀.K*(4*H+2)
  let V:=t.capacityFactor I+1
  let L:=a₀.K*(V+1)
  let B:=a₀.B
  let Z:=((1+J)*L+B+J)*geometricWord s M H 1
  refine ⟨Z,?_⟩
  intro n h Q N retries hn hN unit xs hx a Λ cap plan hp before
  obtain ⟨⟨data⟩,stages⟩:=geom n h
  have pos : 0<Λ:=Nat.succ_pos _
  let ss:=a.schedule
  let code:=configured (priceSlots W τ) (a.baseCode (cap:=cap) unit) a.edgeTest
  let kern:=fun (j : Fin a.K)=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2
  let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
  let guard:=frameGuard (n:=n) (k:=a.K) (cap:=cap) (b:=a.B) (Q*Λ^2)
  let word:=geometricWord s M H Λ
  have positive : 0<word:=by dsimp [word,geometricWord];positivity
  have fits:=program_rates code a.spec kern (priceCallback a.recipes unit) (List.finRange a.K) s M H Λ data pos stages
  have sub:=CausalCommandPlan.program_sublist I (priceSlots W τ) (fun j=>(a.spec j).stages)
    (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)
  have quota : requestsFit ss word:=fun j p hit=>fits.2 j p (sub.subset hit)
  have cost:=online_prefix_bits (a.code unit) guard colors ss N retries plan hp xs before fits.1 quota
    (packed_color_width n _ a.seedTime _ positive)
  have sch:=scheduled_bound (List.finRange a.K) (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial)
    (fun j=>(a.spec j).inverseRate) (H*Λ) (fun j _=>stages j)
  simp only [List.length_finRange] at sch
  have win : ss.length≤J*Λ:=by
    have f:=sub.length_le.trans sch
    have u : 4*(H*Λ)+2≤(4*H+2)*Λ:=by nlinarith only [pos]
    exact f.trans ((Nat.mul_le_mul_left a.K u).trans_eq (by dsimp [J];ring))
  have capBound : cap≤V*n:=(t.capacity_linear I n hn).trans (Nat.mul_le_mul_right n (by dsimp [V];omega))
  have act : a.K*cap+a.K≤L*n := by
    calc
      _≤a.K*(V*n)+a.K*n:=Nat.add_le_add (Nat.mul_le_mul_left _ capBound) (by simpa using Nat.mul_le_mul_left a.K hn)
      _=L*n:=by dsimp [L];ring
  have n₂ : 1≤n^2:=Nat.one_le_pow _ _ hn
  have mix : xs.length+ss.length≤(1+J)*(n^2*Λ):=by
    calc
      _≤n^2+J*Λ:=Nat.add_le_add hx win
      _≤n^2*Λ+J*(n^2*Λ):=Nat.add_le_add (by simpa using Nat.mul_le_mul_left (n^2) pos)
        (Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right Λ n₂))
      _=_:=by ring
  have clocks : ss.length*N≤J*(n^3*Λ):=by
    calc
      _≤(J*Λ)*n^2:=Nat.mul_le_mul win hN
      _≤(J*Λ)*n^3:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide))
      _=_:=by ring
  have cols : a.B*n≤B*(n^3*Λ):=Nat.mul_le_mul_left _
    ((show n≤n^3 by simpa using Nat.pow_le_pow_right hn (show 1≤3 by decide)).trans
      (by simpa using Nat.mul_le_mul_left (n^3) pos))
  have actions : (xs.length+ss.length)*(a.K*cap+a.K)≤((1+J)*L)*(n^3*Λ) :=
    (Nat.mul_le_mul mix act).trans_eq (by ring)
  have calls:=Nat.add_le_add (Nat.add_le_add actions cols) clocks
  have word_eq : geometricWord s M H Λ=geometricWord s M H 1*Λ^2:=by simp [geometricWord]
  apply cost.trans
  apply (Nat.mul_le_mul_right _ calls).trans_eq
  rw [word_eq];dsimp [Z];ring

end MatchingPTAS.CausalCall
