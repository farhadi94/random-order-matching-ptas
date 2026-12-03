import MatchingPTAS.ResourceSerialRadix
import MatchingPTAS.ResourceSerialFilters

namespace MatchingPTAS.Resources.Serial

def indexPairs (j : ℕ) : List (Fin j×Fin j) :=
  ((List.finRange j).flatMap (fun a=>(List.finRange j).map (fun b=>(a,b)))).filter (fun p=>decide (p.1<p.2))

theorem index_pairs (j : ℕ) (a b : Fin j) : (a,b)∈indexPairs j ↔ a<b:=by simp [indexPairs]

theorem pairs_length (j : ℕ) : (indexPairs j).length≤j*j:=by
  apply (List.length_filter_le ..).trans
  simp [List.length_flatMap]

def monotoneDigits {w j} (digits : Fin j→Word w) :=
  checkAll (fun p : Fin j×Fin j=>below (digits p.1) (digits p.2)) (indexPairs j) 0

theorem monotone_digits {w j m} (digits : Fin j→Word w) (target : Fin j→Fin m)
    (data : ∀i,val (digits i)=(target i).val) :
    (monotoneDigits digits).result=decide (StrictMono target) ∧
    (monotoneDigits digits).gates≤(j*j)*(6*w+1) := by
  obtain ⟨eq,c⟩:=check_all (fun p : Fin j×Fin j=>below (digits p.1) (digits p.2)) (indexPairs j) 0 (6*w+1)
    (fun p _=>(below_spec ..).2.le)
  constructor
  · apply Bool.eq_iff_iff.mpr
    change (checkAll _ _ 0).result=true ↔ _
    rw [eq,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro h a b hab
      have v:=h (a,b) ((index_pairs ..).mpr hab)
      apply Fin.lt_def.mpr;simpa only [(below_spec ..).1,data,decide_eq_true_eq] using v
    · intro h z hz
      obtain ⟨a,b⟩:=z
      simpa only [(below_spec ..).1,data,decide_eq_true_eq] using (Fin.lt_def.mp (h ((index_pairs ..).mp hz)))
  · change (checkAll _ _ _).gates≤_
    simp only [Nat.zero_add] at c;exact c.trans (Nat.mul_le_mul_right (6*w+1) (pairs_length j))

def tupleCheck {m j w} (z : Fin (m^j)) :=
  let digits:=radix (fromNat w m) j (fromNat w z.val)
  let mono:=monotoneDigits digits.result
  (digits.result,mono.result,digits.gates+mono.gates)

theorem tuple_check {m j w} (mpos : 0<m) (baseFits : m<2^w) (z : Fin (m^j)) (indexFits : z.val<2^w) :
    let r:=tupleCheck (w:=w) z
    (∀i : Fin j,val (r.1 i)=(finFunctionFinEquiv.symm z i).val) ∧
    r.2.1=decide (StrictMono (finFunctionFinEquiv.symm z)) ∧ r.2.2≤j*(w*(6*(w+1)))+(j*j)*(6*w+1) := by
  obtain ⟨digits,g⟩:=tuple_wires mpos baseFits z indexFits
  obtain ⟨pass,c⟩:=monotone_digits _ _ digits
  exact ⟨digits,pass,Nat.add_le_add g.le c⟩

theorem tuple_check_all {m j w} (baseFits : m<2^w) (z : Fin (m^j)) (indexFits : z.val<2^w) :
    let r:=tupleCheck (w:=w) z
    (∀i : Fin j,val (r.1 i)=(finFunctionFinEquiv.symm z i).val) ∧
    r.2.1=decide (StrictMono (finFunctionFinEquiv.symm z)) ∧ r.2.2≤j*(w*(6*(w+1)))+(j*j)*(6*w+1) := by
  by_cases pos:0<m
  · exact tuple_check pos baseFits z indexFits
  · have mz:m=0:=by omega
    subst m
    cases j with
    | zero=>
      have mono:StrictMono (finFunctionFinEquiv.symm z):=by intro i;exact i.elim0
      exact ⟨fun i=>i.elim0,by simp [mono,tupleCheck,radix,monotoneDigits,indexPairs,checkAll],
        by simp [tupleCheck,radix,monotoneDigits,indexPairs,checkAll]⟩
    | succ j=>have bad:=z.isLt;simp at bad

end MatchingPTAS.Resources.Serial
