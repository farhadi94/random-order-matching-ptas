import MatchingPTAS.WeightRouterSigned
import MatchingPTAS.WeightRouterBudget

/-! Bit overhead for materializing signed addresses before calling the
rounding and retirement circuits. Previously held keys already contain
their signed block number. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial Finset WeightSparseBank
variable {n b : ℕ}

theorem decoded_offset (b B : ℕ) (hb : 1<b) (i : Fin b) (count : Word (2*B+1)) (hc:val count≤2*B) :
    let out:=offsetWords b B i count
    let signed:=signedFromBias out.result.2 (B+b)
    signed.result.read=WeightClasses.block b i ((val count:ℤ)-B) ∧ signed.gates=16*(offsetWidth b B)+1 := by
  intro out signed
  have low:B+b≤b*(B+b):=by simpa using Nat.mul_le_mul_right (B+b) (show 1≤b by omega)
  have fits : B+b<2^(offsetWidth b B):=(show B+b≤offsetWidth b B from by unfold offsetWidth;omega).trans_lt (offsetWidth b B).lt_two_pow_self
  have actual:=from_bias out.result.2 (B+b) fits
  exact ⟨actual.1.trans (offset_words b B hb i count hc).2.1,actual.2⟩

def signedAddressGates (b B : ℕ) :=
  let w:=B+2*b+2
  w*(10*(b+w))+25*(b+w+(2*b+1)+1)+2

theorem available_exponents (hb : 1<b) (B:ℕ) (q : List (Record n)) (fit : ∀z∈q,recordBound B z)
    (x : Record n) (fitX:recordBound B x) (k : Key b) (source:k∈(shape (rules n b) q).keys∪hits b x)
    (extra:ℕ) (small:extra≤b) :
    (signedExponent k extra).result.read=exponent k+extra ∧ (signedExponent k extra).gates≤signedAddressGates b B := by
  have h:=signed_exponent k extra
  have width : keyWidth k≤B+2*b+2:=Nat.succ_le_succ ((Nat.log_le_self _ _).trans (update_exponents hb q fit x fitX k source).2.2)
  have len : indexBits (k.1.val+1+extra)≤2*b+1:=by
    have a:=Nat.log_le_self 2 (k.1.val+1+extra);have b':=k.1.isLt
    unfold indexBits;omega
  refine ⟨h.1,h.2.trans ?_⟩
  unfold signedAddressGates
  dsimp only
  gcongr

def addressCost (B b T : ℕ) :=
  b*(16*(offsetWidth b B)+1)+(T+2*b)*signedAddressGates b B

theorem signed_update_work (hb:1<b) (hn:0<n) (B:ℕ) (q : List (Record n)) (fit:∀y∈q,recordBound B y)
    (x : Record n) (fitX:recordBound B x) (old:List (Key b)) (unique:old.Nodup)
    (keys:old.toFinset=(shape (rules n b) q).keys)
    (newKeys:List (Key b)) (size:newKeys.length≤b) (hit:∀k∈newKeys,k∈hits b x) :
    let T:=b*(b+Nat.log b n+1)
    let A:=rowBits x
    let count:=(classCount b x).result
    let decode:=fun i:Fin b=>(signedFromBias (offsetWords b A i count).result.2 (A+b)).gates
    let cost0:=fun k:Key b=>(signedExponent k 0).gates
    let cost1:=fun k:Key b=>(signedExponent k b).gates
    ((List.finRange b).map decode).sum + ((old++newKeys).map cost1).sum + (newKeys.map cost0).sum≤addressCost B b T := by
  intro T A count decode cost0 cost1
  have ia : A≤B:=row_bits_le B x fitX
  have small:T≥old.length:=by rw [←List.toFinset_card_of_nodup unique,keys];exact prefix_count hn hb q
  have boundSum {K} (xs:List K) (f:K→ℕ) (max:ℕ) (each:∀k∈xs,f k≤max) : (xs.map f).sum≤xs.length*max:=by
    induction xs with
    | nil=>simp
    | cons k xs ih=>simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (each k List.mem_cons_self) (ih (fun y h=>each y (List.mem_cons_of_mem _ h)))
  have src (k) (h:k∈old++newKeys) : k∈(shape (rules n b) q).keys∪hits b x:=by
    rcases List.mem_append.mp h with a|a
    · exact mem_union_left _ (keys ▸ List.mem_toFinset.mpr a)
    · exact mem_union_right _ (hit k a)
  have z:=boundSum (List.finRange b) decode (16*offsetWidth b B+1) (fun i _=>by
    have dec:=decoded_offset b A hb i count (class_count_value b x hb).2
    change _≤_;rw [show decode i=_ from dec.2];unfold offsetWidth;gcongr)
  have a:=boundSum (old++newKeys) cost1 _ (fun k hk=>(available_exponents hb B q fit x fitX k (src _ hk) b (by omega)).2)
  have f:=boundSum newKeys cost0 _ (fun k hk=>(available_exponents hb B q fit x fitX k (src _ (List.mem_append_right _ hk)) 0 (by omega)).2)
  rw [List.length_finRange] at z
  rw [List.length_append] at a
  have e:=Nat.mul_le_mul_right (signedAddressGates b B) (Nat.add_le_add small size)
  have su:=Nat.mul_le_mul_right (signedAddressGates b B) size
  unfold addressCost
  rw [show T+2*b=(T+b)+b from by omega,Nat.add_mul]
  omega

end MatchingPTAS.WeightBlocks
