import MatchingPTAS.WeightSerialKey
import MatchingPTAS.ResourceSerialArchive

/-! Generate the keys at the b offsets once per input and compare signed
bank addresses directly. A signed address consists of a sign and a
magnitude, with zero represented as nonnegative. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial Finset
variable {n b : ℕ}
def gatherKeys (f : Fin b→WithGates (Option (Key b))) : List (Fin b)→WithGates (List (Key b))
  | []=>⟨[],0⟩
  | i::is=>
    let k:=f i
    let tail:=gatherKeys f is
    ⟨k.result.toList++tail.result,k.gates+tail.gates⟩

theorem gather_keys (f : Fin b→WithGates (Option (Key b))) (is : List (Fin b)) (c : ℕ) (bound : ∀i,(f i).gates≤c) :
    (gatherKeys f is).result=is.filterMap (fun i=>(f i).result) ∧ (gatherKeys f is).gates≤ is.length*c := by
  induction is with
  | nil=>simp [gatherKeys]
  | cons i is ih=>
    constructor
    · simp only [gatherKeys,ih.1,List.filterMap_cons];cases (f i).result <;> rfl
    · change (f i).gates+(gatherKeys f is).gates≤_
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (bound i) ih.2

def classGates (b B : ℕ) :=
  let w:=1+B*b
  2*B*(5*B*b*(1+B*b)+2*(5*w*(B+w))+6*(B+w)+5*(2*B+1))

def makeHitKeys (b : ℕ) (x : Record n) :=
  let count:=classCount b x
  let out:=gatherKeys (fun i=>offsetKey b (rowBits x) i count.result) (List.finRange b)
  (⟨out.result,count.gates+out.gates⟩ : WithGates (List (Key b)))

theorem make_hit_keys (b : ℕ) (hb:1<b) (x : Record n) :
    (makeHitKeys b x).result.toFinset=hits b x ∧ (makeHitKeys b x).result.length≤b ∧
      (makeHitKeys b x).gates≤classGates b (rowBits x)+b*offsetGates b (rowBits x) := by
  let c:=classCount b x
  let f:=fun i=>offsetKey b (rowBits x) i c.result
  let t:=gatherKeys f (List.finRange b)
  have run:=gather_keys f (List.finRange b) (offsetGates b (rowBits x)) (fun i=>(offset_key b x hb i).2.le)
  have eq : (makeHitKeys b x).result=(List.finRange b).filterMap (fun i=>(f i).result):=run.1
  refine ⟨?_,eq ▸ (List.length_filterMap_le ..).trans_eq List.length_finRange,?_⟩
  · rw [eq]
    ext k
    simp only [List.mem_toFinset,List.mem_filterMap,hits,mem_image,mem_filter,mem_univ,true_and,List.mem_finRange,true_and]
    apply exists_congr;intro i
    rw [show (f i).result=_ from (offset_key b x hb i).1]
    split <;> simp_all
  · change c.gates+t.gates≤_
    exact Nat.add_le_add (serial_class hb x).2 (by simpa using run.2)

def keyWidth (k : Key b) := Nat.log 2 k.2.natAbs+1

def compareKey (k l : Key b) :=
  let w:=max (keyWidth k) (keyWidth l)
  let off:=equal (fromNat b k.1.val) (fromNat b l.1.val)
  let mag:=equal (fromNat w k.2.natAbs) (fromNat w l.2.natAbs)
  let sign:=gXor (decide (k.2<0)) (decide (l.2<0))
  let same:=gNot sign.result
  let both:=gAnd off.result mag.result
  let eq:=gAnd both.result same.result
  (⟨eq.result,off.gates+mag.gates+sign.gates+same.gates+both.gates+eq.gates⟩ : WithGates Bool)

theorem compare_key (k l : Key b) :
    ((compareKey k l).result=true ↔ k=l) ∧ (compareKey k l).gates=3*b+3*max (keyWidth k) (keyWidth l)+4 := by
  let w:=max (keyWidth k) (keyWidth l)
  let off:=equal (fromNat b k.1.val) (fromNat b l.1.val)
  let mag:=equal (fromNat w k.2.natAbs) (fromNat w l.2.natAbs)
  have oa:=equal_spec (fromNat b k.1.val) (fromNat b l.1.val)
  have ma:=equal_spec (fromNat w k.2.natAbs) (fromNat w l.2.natAbs)
  rw [fromNat_val _ _ (k.1.isLt.trans b.lt_two_pow_self),fromNat_val _ _ (l.1.isLt.trans b.lt_two_pow_self)] at oa
  have fit (h : Key b) (le:keyWidth h≤w) : h.2.natAbs<2^w:=(Nat.lt_pow_succ_log_self (b:=2) (by decide) _).trans_le (Nat.pow_le_pow_right (by decide) le)
  rw [fromNat_val _ _ (fit k (le_max_left ..)),fromNat_val _ _ (fit l (le_max_right ..))] at ma
  constructor
  · change ((off.result && mag.result) && !(xor (decide (k.2<0)) (decide (l.2<0))))=true ↔ _
    rw [Bool.and_eq_true,Bool.and_eq_true,show off.result=true↔_ from oa.1,show mag.result=true↔_ from ma.1]
    constructor
    · rintro ⟨⟨io,im⟩,sg⟩
      apply Prod.ext (Fin.ext io)
      by_cases h:k.2<0 <;> by_cases hh:l.2<0 <;> simp [h,hh] at sg <;> omega
    · rintro rfl;simp
  · change off.gates+mag.gates+1+1+1+1=_
    rw [show off.gates=_ from oa.2,show mag.gates=_ from ma.2]

end MatchingPTAS.WeightBlocks
