import MatchingPTAS.ResourceSerialReductionRegisters
import MatchingPTAS.ResourceBankStorage
import MatchingPTAS.Stream

/-! Original edges may arrive with unreduced positive numerator and
denominator words. The adapter reduces the current pair before passing
its canonical label to the stream algorithm. Width is measured per row. -/
namespace MatchingPTAS.Resources.Serial

structure InputFraction (n : ℕ) where
  edge : Edge n
  width : ℕ
  numerator : Word width
  denominator : Word width
  num_pos : 0<val numerator
  den_pos : 0<val denominator

def InputFraction.record (a : InputFraction n) : Record n :=
  ⟨a.edge,(val a.numerator:ℚ)/val a.denominator,
   div_pos (by exact_mod_cast a.num_pos) (by exact_mod_cast a.den_pos)⟩

def InputFraction.convert (a : InputFraction n) := registerNormalize a.numerator a.denominator

theorem InputFraction.canonical (a : InputFraction n) :
    let p:=a.convert
    val p.result.1=a.record.weight.num.natAbs ∧ val p.result.2=a.record.weight.den ∧
      p.gates≤(2*a.width+1)*(6*a.width+a.width*(6*(a.width+1)))+2*(a.width*(6*(a.width+1))) := by
  unfold convert
  rw [register_normalize]
  exact normalize_words a.numerator a.denominator a.den_pos

theorem InputFraction.fits (a : InputFraction n) (B : ℕ) (small : a.width≤B) : recordBound B a.record := by
  obtain ⟨x,y,_⟩:=a.canonical
  have h:=Nat.pow_le_pow_right (by decide : 1≤2) small
  change a.record.weight.num.natAbs<2^B ∧ a.record.weight.den<2^B
  rw [←x,←y]
  exact ⟨(val_lt _).trans_le h,(val_lt _).trans_le h⟩

def InputFraction.decoded (a : InputFraction n) : Record n :=
  let p:=a.convert
  let r:=a.record.weight
  have num : 0<val p.result.1 := by
    rw [show val p.result.1=r.num.natAbs from a.canonical.1]
    exact Int.natAbs_pos.mpr (Rat.num_pos.mpr a.record.positive).ne'
  have den : 0<val p.result.2 := by rw [show val p.result.2=r.den from a.canonical.2.1];exact r.den_pos
  ⟨a.edge,(val p.result.1:ℚ)/val p.result.2,div_pos (by exact_mod_cast num) (by exact_mod_cast den)⟩

theorem InputFraction.decoded_record (a : InputFraction n) : a.decoded=a.record := by
  have same : (val a.convert.result.1:ℚ)/val a.convert.result.2=a.record.weight := by
    rw [a.canonical.1,a.canonical.2.1,←Int.cast_natCast (R:=ℚ)]
    rw [Int.natAbs_of_nonneg (Rat.num_pos.mpr a.record.positive).le]
    exact a.record.weight.num_div_den
  cases h:a.record with | mk e weight pos=>
    have edge:a.edge=e:=congrArg Record.edge h
    have weightEq:=same.trans (congrArg Record.weight h)
    apply (Record.mk.injEq ..).mpr
    exact ⟨edge,weightEq⟩

noncomputable def readInput {n : ℕ} (A : OnePass n) (p : PMF A.State) (xs : List (InputFraction n)) :=
  xs.foldl (fun s a=>(s.1.bind (fun z=>A.step z a.decoded),s.2+a.convert.gates)) (p,0)

theorem read_input {n : ℕ} (A : OnePass n) (p : PMF A.State) (xs : List (InputFraction n)) (B : ℕ)
    (precision : ∀a∈xs,a.width≤B) :
    (readInput A p xs).1=A.read p (xs.map InputFraction.record) ∧
      (readInput A p xs).2≤xs.length*((2*B+1)*(6*B+B*(6*(B+1)))+2*(B*(6*(B+1)))) := by
  induction xs using List.reverseRecOn with
  | nil=>simp [readInput,OnePass.read]
  | append_singleton xs a ih=>
    have ⟨same,bill⟩:=ih (fun r h=>precision r (List.mem_append_left _ h))
    have w:=precision a (by simp)
    have cost:=a.canonical.2.2.trans (show _≤(2*B+1)*(6*B+B*(6*(B+1)))+2*(B*(6*(B+1))) by gcongr)
    simp only [readInput,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,
      List.map_cons,List.map_nil,OnePass.read_append,List.length_append,List.length_singleton]
    exact ⟨by rw [show a.decoded=a.record from a.decoded_record,←same];rfl,
      by rw [Nat.add_mul,Nat.one_mul];exact Nat.add_le_add bill cost⟩

end MatchingPTAS.Resources.Serial
