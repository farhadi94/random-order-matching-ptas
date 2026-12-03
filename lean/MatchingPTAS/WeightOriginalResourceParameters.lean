import MatchingPTAS.WeightOriginalTableLimit
import MatchingPTAS.WeightRouterResidentPlan

/-! One limit covers the original-label table, the resident address list
(including repeated addresses), and each terminal search's raw records.
The search radius is fixed before the input size is known. -/
namespace MatchingPTAS.CausalCall
open UnknownLength Resources WeightBlocks

theorem original_resource_parameters {b : ℕ} (hb : 20≤b) {τ : ℚ}
    (t : TuningInput (b^b) τ) (I s e : ℕ) :
    ∃Z d L : ℕ,∀n h Q tries,0<n →
      let Λ:=logBudget n h
      let T:=publicThreshold t I n (h+1) b (t.errorCount I)
      let r:=fairResidentPlan t hb I n h Q T s e tries
      let p:=fairSourcePlan t hb I n h Q T s e tries
      b*(b+Nat.log b n+1)*r.limit≤Z*n*Λ^d ∧ p.rowsLimit≤Z*n*Λ^d ∧ p.radiusLimit≤L := by
  have base : 1<b:=by omega
  obtain ⟨Z,d,limit⟩:=original_table_limit base t I
  refine ⟨Z,d,max e (max s t.decoder),?_⟩
  intro n h Q tries hn Λ T r p
  let a:=t.program I n scoreDen
  let cap:=2*n*(b^b*b*level b n h)
  let j:=bankSize n (1+1/(b:ℝ)/((b^b:ℕ):ℝ))
  let hi:=max (2*n*T) (2*a.K*t.capacity I n)
  let keys:=b*(b+Nat.log b n+1)
  have jk : 1≤j:=Nat.succ_pos _
  have count : 1≤keys:=Nat.mul_pos (by omega) (Nat.succ_pos _)
  have per : r.limit≤cap+j*hi:=fair_resident_size t hb I n h Q T s e tries
  have budget : keys*(cap+j*hi)≤Z*n*Λ^d:=limit n h hn
  have row : hi≤j*hi:=by simpa using Nat.mul_le_mul_right hi jk
  have all : cap+j*hi≤keys*(cap+j*hi):=by simpa using Nat.mul_le_mul_right _ count
  obtain ⟨raw,rad⟩:=fair_source_limits t hb I n h Q T s e tries
  have enough : a.K*t.capacity I n≤hi:=by
    apply le_trans _ (le_max_right .. : 2*a.K*t.capacity I n≤hi)
    rw [two_mul,Nat.add_mul];omega
  have cutoff : 2*n*T≤hi:=le_max_left ..
  refine ⟨(Nat.mul_le_mul_left keys per).trans budget,raw.trans (le_trans ?_ (all.trans budget)),rad⟩
  change max cap (max (2*n*T) (a.K*t.capacity I n))≤cap+j*hi
  omega

end MatchingPTAS.CausalCall
