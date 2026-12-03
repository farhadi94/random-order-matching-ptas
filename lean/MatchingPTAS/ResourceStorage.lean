import MatchingPTAS.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # Bit encodings of physical records, capped archives and parallel arrays

The storage theorem concerns an explicitly sized memory layout. To apply it to
the complete algorithm one must still bound the number and widths of its
allocated arrays and specify the transition/scratch-space implementation.
-/
namespace MatchingPTAS.Resources

def Fits (b : ℕ) (x : ℕ) := x<2^b

/-- A physical record includes both endpoint IDs and its positive rational
weight in canonical numerator/denominator form. -/
def SmallRecord (n B : ℕ) := {x : Record n // Fits B x.weight.num.natAbs ∧ Fits B x.weight.den}

def pack₂ {x y : ℕ} (a : Fin (2^x)) (b : Fin (2^y)) : Fin (2^(x+y)) :=
  (finCongr (pow_add 2 x y).symm) (finProdFinEquiv (a,b))

theorem pack₂_inj {x y : ℕ} {a a' : Fin (2^x)} {b b' : Fin (2^y)} (h : pack₂ a b=pack₂ a' b') :
    a=a' ∧ b=b' := by
  have e := finProdFinEquiv.injective ((finCongr _).injective h)
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

def packRecord {n B v : ℕ} (labels : n≤2^v) (r : SmallRecord n B) : Fin (2^((v+v)+(B+B))) :=
  pack₂ (pack₂ ⟨r.1.edge.lo.val,r.1.edge.lo.isLt.trans_le labels⟩
    ⟨r.1.edge.hi.val,r.1.edge.hi.isLt.trans_le labels⟩)
    (pack₂ ⟨r.1.weight.num.natAbs,r.2.1⟩ ⟨r.1.weight.den,r.2.2⟩)

theorem packRecord_injective {n B v : ℕ} (labels : n≤2^v) :
    Function.Injective (packRecord (B:=B) labels) := by
  intro x y h
  obtain ⟨he,hw⟩ := pack₂_inj h
  obtain ⟨lo,hi⟩ := pack₂_inj he
  obtain ⟨num,den⟩ := pack₂_inj hw
  have edge : x.1.edge = y.1.edge := Edge.ext (Fin.ext (congrArg (fun z : Fin (2^v) => z.val) lo)) (Fin.ext (congrArg (fun z : Fin (2^v) => z.val) hi))
  have nn : x.1.weight.num = y.1.weight.num := by
    have e : (x.1.weight.num.natAbs:ℤ) = y.1.weight.num.natAbs := by exact_mod_cast congrArg Fin.val num
    simpa [Int.natAbs_of_nonneg (Rat.num_pos.mpr x.1.positive).le,
      Int.natAbs_of_nonneg (Rat.num_pos.mpr y.1.positive).le] using e
  have dd : x.1.weight.den=y.1.weight.den := congrArg Fin.val den
  have we : x.1.weight=y.1.weight := by
    calc
      _ = (x.1.weight.num:ℚ)/x.1.weight.den := x.1.weight.num_div_den.symm
      _ = (y.1.weight.num:ℚ)/y.1.weight.den := by rw [nn,dd]
      _ = _ := y.1.weight.num_div_den
  have record_ext {a b : Record n} (e : a.edge=b.edge) (w : a.weight=b.weight) : a=b := by
    cases a; cases b; cases e; cases w; rfl
  exact Subtype.ext (record_ext edge we)

/-- A none sentinel uses one extra bit for an unoccupied edge slot. -/
def packSlot {n B v : ℕ} (labels : n≤2^v) (opt : Option (SmallRecord n B)) :
    Fin (2^(((v+v)+(B+B))+1)) := match opt with
  | none => ⟨0,by positivity⟩
  | some r => ⟨(packRecord labels r).val+1,by
    have h := (packRecord labels r).isLt
    rw [pow_succ]; omega⟩

theorem packSlot_injective {n B v : ℕ} (labels : n≤2^v) :
    Function.Injective (packSlot (B:=B) labels) := by
  intro x y h; cases x <;> cases y
  · rfl
  · have := congrArg Fin.val h; simp [packSlot] at this
  · have := congrArg Fin.val h; simp [packSlot] at this
  · exact congrArg some (packRecord_injective labels (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))))

/-- Fixed-size registers admit an injective bit encoding, including stale or
unused slots. No entropy or average-case claim enters the space cap. -/
def packArray {N b : ℕ} (z : Fin N → Fin (2^b)) : Fin (2^(b*N)) :=
  finCongr (pow_mul 2 b N).symm (finFunctionFinEquiv z)

theorem packArray_injective (N b : ℕ) : Function.Injective (packArray (N:=N) (b:=b)) :=
  fun _ _ eq => finFunctionFinEquiv.injective ((finCongr _).injective eq)

structure Memory (n B v k s W : ℕ) where
  edges : Fin k → Option (SmallRecord n B)
  registers : Fin s → Fin (2^W)

def packMemory {n B v k s W : ℕ} (labels : n≤2^v) (m : Memory n B v k s W) :
    Fin (2^((((v+v)+(B+B)+1)*k)+W*s)) :=
  pack₂ (packArray (fun i => packSlot labels (m.edges i))) (packArray m.registers)

theorem packMemory_injective {n B v k s W : ℕ} (labels : n≤2^v) :
    Function.Injective (packMemory (B:=B) (k:=k) (s:=s) (W:=W) labels) := by
  rintro ⟨e,r⟩ ⟨e',r'⟩ h
  obtain ⟨eh,rh⟩ := pack₂_inj h
  have er := packArray_injective _ _ eh
  have ee : e=e' := funext fun i => packSlot_injective labels (congrFun er i)
  have rr := packArray_injective _ _ rh
  change r=r' at rr; subst e';subst r';rfl

/-- Bit target for capped subgraphs, per-vertex arrays and all currently
active copies. k and s count slots across all concurrent instances. -/
theorem storage_budget (n Λ B v k s W A C Q : ℕ) (pos : 1≤Λ) (ids : v≤Λ)
    (edge_slots : k≤A*n*Λ^C) (register_slots : s≤A*n*Λ^C) (width : W≤A*Λ^Q) :
    ((v+v)+(B+B)+1)*k+W*s ≤ (3*A+A^2)*n*Λ^(C+Q)*(B+Λ) := by
  have pw : 1≤Λ^Q := Nat.one_le_pow _ _ pos
  have pC : 1≤Λ^C := Nat.one_le_pow _ _ pos
  have q : 1≤B+Λ := by omega
  have eb : (v+v)+(B+B)+1 ≤ 3*(B+Λ) := by omega
  have emax := Nat.mul_le_mul eb edge_slots
  have rmax := Nat.mul_le_mul width register_slots
  have eprod := Nat.mul_le_mul_left (3*(B+Λ)*(A*n*Λ^C)) pw
  have rprod := Nat.mul_le_mul_left ((A*Λ^Q)*(A*n*Λ^C)) q
  rw [pow_add]
  nlinarith

end MatchingPTAS.Resources
