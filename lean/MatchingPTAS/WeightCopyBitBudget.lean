import MatchingPTAS.WeightRetryBudget
import MatchingPTAS.CausalFairPrefixBudget
import MatchingPTAS.WeightCopyStarts

/-! Count fair bits over all weight blocks ever created, including retired
blocks and unfinished prefix-length guesses. Each original record can
start at most one block for each public offset. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources WeightBlocks WeightSparseBank UnknownLength Finset
open scoped Classical

def elapsedRows {n b : ℕ} (xs : List (Record n)) (v : Fin xs.length×Key b) (N : ℕ) :=
  let active:=fun (i : Fin xs.length)=>decide (v.1 ≤ i ∧ v.2 ∈ WeightBlocks.hits b (xs[i.val]) ∧
    v.2∈(shape (rules n b) (xs.take (i.val+1))).keys)
  (((List.finRange xs.length).filter active).map (fun i=>reweight b v.2.1 v.2.2 xs[i.val])).take N

theorem elapsed_length {n b : ℕ} (xs : List (Record n)) (v : Fin xs.length×Key b) (N : ℕ) :
    (elapsedRows xs v N).length≤xs.length:=by
  dsimp only [elapsedRows]
  rw [List.length_take,List.length_map]
  apply (Nat.min_le_right ..).trans
  calc
    _ ≤ (List.finRange xs.length).length:=List.length_filter_le ..
    _ = _:=List.length_finRange

theorem TuningInput.portfolio_bits {b : ℕ} (hb : 20≤b) {τ : ℚ} (t : TuningInput (b^b) τ) (I Q R H : ℕ) :
    ∃C : ℕ,∀{n : ℕ},0<n→∀h (xs : List (Record n)),xs.length≤n^2 →
      let Λ:=logBudget n (h+1)
      let f:=1+(1/(b:ℝ))/((b^b:ℕ):ℝ)
      let J:=bankSize n f
      let horizon:=fun j : Fin J=>LengthGrid.lengthAt f j.val
      let a:=t.program I n scoreDen
      let cap:=t.capacity I n
      let tries:=retryExponent a.K R H 0 a.B Λ+2*(level b n h+1)
      let N:=fun j=>min (horizon j) (n*n)
      ∀(plan : (Fin xs.length×Key b)→(j:Fin J)→{p//p∈(fairQuotas (N j) tries a.schedule).support})
       (before : (Fin xs.length×Key b)→Fin J→ℕ→Option (Frame n a.K cap a.B)),
      (∑v∈starts b xs,∑j : Fin J,
        onlineBitCharge (a.code (n:=n) (cap:=cap) inputUnits) (frameGuard (Q*Λ^2))
          (packedColorTree n a.seedTime (outerRowSlots a.seedTime)) a.schedule (N j) tries
          (plan v j).val (elapsedRows xs v (horizon j)) (before v j)) ≤ C*n^5*Λ^5 := by
  obtain ⟨Z,charge⟩:=t.fair_prefix_budget I
  obtain ⟨D,run⟩:=all_prefix_copy_cost (by omega : 1<b)
  let a₀:=t.program I 0 scoreDen
  let P:=retryExponent a₀.K R H 0 a₀.B 1+4*b+6
  refine ⟨b*D*Z*P,?_⟩
  intro n hn h xs size Λ f J horizon a cap tries N plan before
  let cost:=fun (v : Fin xs.length×Key b) (j : Fin J)=>
    onlineBitCharge (a.code (n:=n) (cap:=cap) inputUnits) (frameGuard (Q*Λ^2))
      (packedColorTree n a.seedTime (outerRowSlots a.seedTime)) a.schedule (N j) tries (plan v j).val
      (elapsedRows xs v (horizon j)) (before v j)
  have each (v) (j) : cost v j≤Z*n^3*Λ^3*tries:=
    charge n (h+1) Q (N j) tries hn (by dsimp only [N];rw [pow_two];exact Nat.min_le_right ..) inputUnits
      (elapsedRows xs v (horizon j)) ((elapsed_length ..).trans size) _ (plan v j).property (before v j)
  have all:=run hn (h+1) xs size (Z*n^3*Λ^3*tries) cost (fun v _ j=>each v j)
  have waitBits:=retry_steps b n h
  have inc : logBudget n h≤Λ:=by dsimp [Λ,logBudget];omega
  have paid:=waitBits.trans (Nat.mul_le_mul_left _ inc)
  have total : tries≤P*Λ:=by
    have eq : retryExponent a.K R H 0 a.B Λ=retryExponent a₀.K R H 0 a₀.B 1*Λ:=by simp [retryExponent,a,a₀,TuningInput.program]
    dsimp only [tries]
    rw [eq];dsimp only [P];nlinarith only [paid]
  exact all.trans <| (Nat.mul_le_mul_left (b*D*n^2*Λ) (Nat.mul_le_mul_left (Z*n^3*Λ^3) total)).trans_eq (by ring)

end MatchingPTAS.CausalCall
