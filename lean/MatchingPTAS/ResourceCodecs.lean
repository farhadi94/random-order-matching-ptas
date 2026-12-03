import MatchingPTAS.ResourceBankStorage

/-! # Composable fixed-width encodings for actual controller fields -/
namespace MatchingPTAS.Resources

structure Codec (A : Type*) (bits : ℕ) where
  put : A→Fin (2^bits)
  inj : Function.Injective put

def Codec.pair {A B : Type*} {a b} (x : Codec A a) (y : Codec B b) : Codec (A×B) (a+b) where
  put := fun z=>pack₂ (x.put z.1) (y.put z.2)
  inj := fun _ _ eq=>let both:=pack₂_inj eq;Prod.ext (x.inj both.1) (y.inj both.2)

def Codec.vec {A : Type*} {a} (x : Codec A a) (k : ℕ) : Codec (Vector A k) (a*k) where
  put := fun v=>packArray (fun i : Fin k=>x.put v[i.val])
  inj := by
    intro v w h
    apply Vector.ext;intro i hi
    exact x.inj (congrFun (packArray_injective k a h) ⟨i,hi⟩)

def Codec.opt {A : Type*} {a} (x : Codec A a) : Codec (Option A) (a+1) where
  put := fun z=>match z with
    | none=>⟨0,by positivity⟩
    | some s=>⟨(x.put s).val+1,by have := (x.put s).isLt;rw [pow_succ];omega⟩
  inj := by
    intro v w h;cases v <;> cases w
    · rfl
    · have := congrArg Fin.val h;simp at this
    · have := congrArg Fin.val h;simp at this
    · exact congrArg some (x.inj (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))))

def boolCodec : Codec Bool 1 where
  put := fun b=>if b then 1 else 0
  inj := by intro a b;cases a <;> cases b <;> simp

def maskCodec (n : ℕ) : Codec (Finset (Fin n)) n where
  put := fun S=>finCongr (by simp) ((boolCodec.vec n).put (Vector.ofFn fun i=>decide (i∈S)))
  inj := by
    intro A B h
    have bits := (boolCodec.vec n).inj ((finCongr _).injective h)
    ext i
    have v := congrArg (fun z : Vector Bool n=>z[i.val]) bits
    simpa using Bool.eq_iff_iff.mp v

def wordCodec (L : ℕ) : Codec (Fin (2^L)) L := ⟨id,Function.injective_id⟩

def NarrowQ (L : ℕ) := {q : ℚ // Fits L q.num.natAbs ∧ Fits L q.den}

def rationalCodec (L : ℕ) : Codec (NarrowQ L) (1+(L+L)) where
  put := fun q=>pack₂ (boolCodec.put (decide (q.1.num<0))) (pack₂ ⟨q.1.num.natAbs,q.2.1⟩ ⟨q.1.den,q.2.2⟩)
  inj := by
    intro x y eq
    obtain ⟨sgn,nd⟩ := pack₂_inj eq
    have signs := Bool.eq_iff_iff.mp (boolCodec.inj sgn)
    simp only [decide_eq_true_eq] at signs
    obtain ⟨nn,dd⟩ := pack₂_inj nd
    have magn := congrArg Fin.val nn
    have den := congrArg Fin.val dd
    change x.1.num.natAbs=y.1.num.natAbs at magn
    change x.1.den=y.1.den at den
    have num : x.1.num=y.1.num := by omega
    apply Subtype.ext
    calc
      _ = (x.1.num:ℚ)/x.1.den := x.1.num_div_den.symm
      _ = (y.1.num:ℚ)/y.1.den := by rw [num,den]
      _ = _ := y.1.num_div_den

def boxCodec {n v : ℕ} (ids : n≤2^v) (B cap : ℕ) : Codec (Box (SmallRecord n B) cap) (1+(((v+v)+(B+B)+1)*cap)) :=
  ⟨packBox ids,packBox_injective ids⟩

end MatchingPTAS.Resources
