import MatchingPTAS.WeightSerialOffer
import MatchingPTAS.WeightSerialRetire
import MatchingPTAS.WeightBlockResources

/-! Rescaling the actual successful or unsuccessful bounded-copy returns
before the final merge, including negative scale exponents. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength Finset
variable {n b : ℕ}

def reportedWeight (b : ℕ) (x : Record n) := fromNat (indexBits (b^b)) x.weight.num.natAbs

def packetWork (b : ℕ) (u : Packet b n) :=
  ∑ k ∈ u.keys, ∑ x ∈ lookup u k, (offerWords b k (reportedWeight b x)).gates

theorem packet_rescaling (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matching:AlwaysMatching A) (u:Packet b n) (seen:u∈(packets G b A).support) :
    (∀k∈u.keys,∀x∈lookup u k,let p:=offerWords b k (reportedWeight b x)
      (val p.result.1:ℚ)/(val p.result.2:ℚ)=(rescale b hb k x).weight) ∧
    packetWork b u ≤ (b*(b+Nat.log b n+1)*n)*offerGates b (indexBits (b^b)) (B+b) := by
  have live:=packet_keys G A u seen
  let xs:=G.records.toList
  have ord : xs∈G.orders:=(G.mem_orders _).mpr (.refl _)
  have small (k) (hk:k∈u.keys) : (exponent k).natAbs≤B+b:=by
    obtain ⟨a,d⟩:=live_exponent_precision B hb xs (fun w hw=>fit w (mem_toList.mp hw)) k (keys_eq G xs ord ▸ live ▸ hk)
    change -((B:ℤ)+b)≤exponent k at a
    change exponent k≤B at d
    omega
  constructor
  · intro k hk x hx p
    have observed : lookup u k∈(labeledOutput A (input G b k.1 k.2)).support:=by
      rw [←packet_marginal G A k (live ▸ hk)]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨u,seen,rfl⟩
    obtain ⟨belongs,weight⟩:=((input G b k.1 k.2).mem_records x).mp (output_retained A _ _ observed hx)
    let z:=units b k.1 k.2 (G.w x.edge)
    change x.weight=(z:ℚ) at weight
    have bound:z<b^b:=(integer_bounds G hb k.1 k.2 x.edge belongs).2.1
    have fitZ:z<2^indexBits (b^b):=bound.trans (Nat.lt_pow_succ_log_self (b:=2) (by decide) (b^b))
    have w : val (reportedWeight b x)=z:=by
      unfold reportedWeight; rw [weight];simp [fromNat_val _ _ fitZ]
    exact offered_value b hb k x (reportedWeight b x) (by rw [w,weight])
  · let V:=offerGates b (indexBits (b^b)) (B+b)
    have localBound (k) (hk:k∈u.keys) (x:Record n) :
        (offerWords b k (reportedWeight b x)).gates≤V:=by
      apply (offer_words b (by omega) k _).2.2.trans
      dsimp [V,offerGates]
      gcongr <;> exact small k hk
    have sum (k) (hk:k∈u.keys):(∑x∈lookup u k,(offerWords b k (reportedWeight b x)).gates)≤(lookup u k).card*V:=by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum (s:=lookup u k) (fun x _=>localBound k hk x)
    have all:=Finset.sum_le_sum sum
    rw [←Finset.sum_mul] at all
    exact all.trans (Nat.mul_le_mul_right V (all_return_sizes A matching G u seen hn hb))

end MatchingPTAS.WeightBlocks
