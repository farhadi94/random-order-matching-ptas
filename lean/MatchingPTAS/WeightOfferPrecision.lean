import MatchingPTAS.WeightIntegerPowers
import MatchingPTAS.WeightBlockProbability

/-! Size of the rational edge labels compared by the final weighted
decoder, obtained directly from a supported packet of filtered originals. -/
namespace MatchingPTAS.WeightBlocks
open Resources WeightPrecision Finset UnknownLength

def decodedWidth (b B : ℕ) := (b+b^b+1)+(b*(B+b)+1)

def labelPair (b : ℕ) (hb : 0<b) (k : Key b) (z : ℕ) : Fraction :=
  let P := powerPair b hb (exponent k)
  ⟨z*P.num,b*P.den,Nat.mul_pos hb P.positiveDen⟩

theorem labelPair_weight (hb : 1<b) (k : Key b) (x : Record n) (z : ℕ) (weighted : x.weight=z) :
    (labelPair b (by omega) k z).val=(rescale b hb k x).weight := by
  let P := powerPair b (by omega) (exponent k)
  have scale := powerPair_value b (show 0<b by omega) (exponent k)
  change P.val=(b:ℚ)^(exponent k) at scale
  change (((z*P.num:ℕ):ℚ)/((b*P.den:ℕ):ℚ))=x.weight*(b:ℚ)^(exponent k)/b
  rw [weighted,←scale];push_cast;unfold Fraction.val;ring

theorem labelPair_fits (hb : 1<b) (k : Key b) (B z : ℕ) (small : z<b^b)
    (lo : -((B:ℤ)+b)≤exponent k) (hi : exponent k≤B) :
    let F := labelPair b (by omega) k z
    Fits (decodedWidth b B) F.num ∧ Fits (decodedWidth b B) F.den := by
  have bounds := powerPair_fits b (show 0<b by omega) (exponent k) (B+b) (by push_cast;omega) (by push_cast;omega)
  have cap (w : ℕ) (h : w≤b+b^b+1) : w<2^(b+b^b+1) := h.trans_lt (b+b^b+1).lt_two_pow_self
  have mul {x y u v : ℕ} (hx : x<2^u) (hy : y<2^v) : x*y<2^(u+v) := by
    rw [pow_add];exact (Nat.mul_le_mul_right _ hx.le).trans_lt (Nat.mul_lt_mul_of_pos_left hy (by positivity))
  exact ⟨mul (cap z (by omega)) bounds.1,mul (cap b (by omega)) bounds.2⟩

theorem offered_fraction (G : GraphInput n) (hb : 1<b) (B : ℕ) (original : ∀x∈G.records,recordBound B x)
    (A : Labeled n) (u : Packet b n) (obs : u∈(packets G b A).support)
    (y : Record n) (seen : y∈offered hb u.keys (lookup u)) :
    ∃F : Fraction,F.val=y.weight ∧ Fits (decodedWidth b B) F.num ∧ Fits (decodedWidth b B) F.den := by
  obtain ⟨k,key,mem⟩ := mem_biUnion.mp seen
  obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
  have live : k∈live G b := packet_keys G A u obs ▸ key
  have possible : lookup u k∈((packets G b A).map (fun s => lookup s k)).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨u,obs,rfl⟩
  rw [packet_marginal G A k live] at possible
  obtain ⟨member,weight⟩ := ((input G b k.1 k.2).mem_records x).mp (output_retained A _ _ possible hx)
  have bound := (integer_bounds G hb k.1 k.2 x.edge member).2.1
  let xs := G.records.toList
  have order : xs∈G.orders := (G.mem_orders _).mpr (.refl _)
  have limits := live_exponent_precision B hb xs (fun w hw => original w (mem_toList.mp hw)) k (keys_eq G xs order ▸ live)
  let z := units b k.1 k.2 (G.w x.edge)
  exact ⟨labelPair b (by omega) k z,labelPair_weight hb k x z weight,labelPair_fits hb k B z bound limits.1 limits.2⟩

end MatchingPTAS.WeightBlocks
