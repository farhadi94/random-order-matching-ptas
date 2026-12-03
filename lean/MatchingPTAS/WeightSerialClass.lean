import MatchingPTAS.WeightSerialThreshold

/-! The class of an arriving rational is found by a sequence of physical
threshold comparisons. A single bounded binary accumulator counts them,
so that no array of thresholds is stored. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial Finset

def countThresholds (w : ℕ) (test : ℕ→WithGates Bool) : ℕ→WithGates (Word w)
  | 0=>⟨zero w,0⟩
  | k+1=>
    let old:=countThresholds w test k
    let new:=test k
    let add:=plus old.result (zero w) new.result
    ⟨add.result.1,old.gates+new.gates+add.gates⟩

theorem count_thresholds (w : ℕ) (test : ℕ→WithGates Bool) (k work : ℕ) (fits : k<2^w)
    (cost : ∀i,i<k→(test i).gates≤work) :
    let result:=countThresholds w test k
    val result.result=((range k).filter (fun i=>(test i).result)).card ∧ result.gates≤k*(work+5*w) := by
  induction k with
  | zero=>simp [countThresholds]
  | succ k ih=>
    have prior:=ih (by omega) (fun i hi=>cost i (Nat.lt_succ_of_lt hi))
    let C:=(range k).filter (fun i=>(test i).result)
    have count : C.card≤k:=(card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have a:=plus_value (countThresholds w test k).result (zero w) (test k).result
    rw [val_zero,add_zero,prior.1] at a
    have small : C.card+bit (test k).result<2^w:=by
      cases h:(test k).result <;> simp [bit] <;> omega
    have x : (plus (countThresholds w test k).result (zero w) (test k).result).result.2=false:=by
      cases eq:(plus (countThresholds w test k).result (zero w) (test k).result).result.2
      · rfl
      · change _+2^w*bit _=C.card+bit (test k).result at a
        rw [eq,show bit true=1 from rfl,Nat.mul_one] at a
        omega
    rw [x] at a
    simp only [bit,Bool.false_eq_true,ite_false,mul_zero,add_zero] at a
    constructor
    · change val (plus (countThresholds w test k).result (zero w) (test k).result).result.1=_
      rw [a,range_add_one,filter_insert]
      by_cases yes : (test k).result=true <;> simp [yes,bit]
    · change (countThresholds w test k).gates+(test k).gates+(plus _ _ _).gates≤_
      rw [plus_gates]
      apply (Nat.add_le_add_right (Nat.add_le_add prior.2 (cost _ (Nat.lt_succ_self _))) (5*w)).trans
      exact (show k*(work+5*w)+work+5*w=(k+1)*(work+5*w) by ring).le

def serialThreshold (b : ℕ) (x : Record n) (i : ℕ) :=
  let B:=rowBits x
  powerBelow b ((i:ℤ)-B+1) (fromNat B x.weight.num.natAbs) (fromNat B x.weight.den)

def serialClass (b : ℕ) (x : Record n) :=
  let B:=rowBits x
  let t:=countThresholds (2*B+1) (serialThreshold b x) (2*B)
  (⟨(val t.result:ℤ)-B,t.gates⟩ : WithGates ℤ)

theorem serial_class {b : ℕ} (hb : 1<b) (x : Record n) :
    let B:=rowBits x
    let w:=1+B*b
    let work:=5*B*b*(1+B*b)+2*(5*w*(B+w))+6*(B+w)
    (serialClass b x).result=Int.log b x.weight ∧ (serialClass b x).gates≤2*B*(work+5*(2*B+1)) := by
  intro B w work
  have per (i : ℕ) (hi : i<2*B) : (serialThreshold b x i).gates≤work := by
    let e:=(i:ℤ)-B+1
    have abs : e.natAbs≤B:=by dsimp [e];omega
    have bound:=(original_comparison b (by omega) x e).2
    change (serialThreshold b x i).gates≤_ at bound
    apply bound.trans
    rw [power_width]
    dsimp only [work,w]
    gcongr
  have run:=count_thresholds (2*B+1) (serialThreshold b x) (2*B) work
    ((2*B).lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) per
  refine ⟨?_,run.2⟩
  rw [←comparison_class b hb x]
  change ((val (countThresholds _ _ _).result:ℕ):ℤ)-B=_
  rw [run.1]
  unfold classByComparisons
  have equal : ((range (2*B)).filter (fun j=>(serialThreshold b x j).result))=
      ((range (2*B)).filter (fun j : ℕ=>(b:ℚ)^((j:ℤ)-B+1)≤x.weight)) := by
    ext i
    simp only [mem_filter]
    exact and_congr_right (fun _=>(original_comparison b (by omega) x ((i:ℤ)-B+1)).1)
  rw [equal]

end MatchingPTAS.WeightBlocks
