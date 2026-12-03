import MatchingPTAS.WeightBlockArithmetic
import MatchingPTAS.ResourceCodecs

/-! Finite addresses for live weight blocks and fixed-length encodings for
tables with a bounded number of entries. -/
namespace MatchingPTAS.WeightBlocks
open WeightSparseBank Resources Finset

def exponent (k : Key b) : ℤ := k.1+(b:ℤ)*k.2+1

def BoundedKey (b B : ℕ) := {k : Key b // -((B:ℤ)+b)≤exponent k ∧ exponent k≤B}

def keyAddress (k : BoundedKey b B) : Fin (2^b) × Fin (2^(B+B+b)) :=
  (⟨k.val.1.val, k.val.1.isLt.trans b.lt_two_pow_self⟩,
   ⟨(exponent k.val+B+b).toNat, by
     have h := k.property
     have small : (exponent k.val+B+b).toNat ≤ B+B+b := by omega
     exact small.trans_lt (B+B+b).lt_two_pow_self⟩)

theorem keyAddress_injective (hb : 1<b) : Function.Injective (keyAddress (b:=b) (B:=B)) := by
  intro x y h
  have e₁ := congrArg (fun p : Fin (2^b) × Fin (2^(B+B+b)) => p.1.val) h
  have e₂ := congrArg (fun p : Fin (2^b) × Fin (2^(B+B+b)) => p.2.val) h
  change x.val.1.val=y.val.1.val at e₁
  change (exponent x.val+B+b).toNat=(exponent y.val+B+b).toNat at e₂
  have a := x.property;have c := y.property
  have eq : exponent x.val=exponent y.val := by omega
  apply Subtype.ext;apply Prod.ext (Fin.ext e₁)
  unfold exponent at eq
  have iEq : (x.val.1.val:ℤ)=y.val.1.val := by exact_mod_cast e₁
  have same : (b:ℤ)*x.val.2=(b:ℤ)*y.val.2 := by omega
  exact mul_left_cancel₀ (by exact_mod_cast (show b≠0 by omega)) same

def keyCodec (B : ℕ) (hb : 1<b) : Codec (BoundedKey b B) (b+(B+B+b)) :=
  let c := (wordCodec b).pair (wordCodec (B+B+b))
  ⟨fun k => c.put (keyAddress k),c.inj.comp (keyAddress_injective hb)⟩

noncomputable def setCodec {A : Type} (c : Codec A w) (t : ℕ) :
    Codec {S : Finset A // S.card≤t} ((w+1)*t) := by
  classical
  let slots (S : Finset A) := Vector.ofFn (fun j : Fin t => S.toList[j.val]?)
  let fmt := c.opt.vec t
  refine ⟨fun S => fmt.put (slots S.val),?_⟩
  intro S T h
  have eq := fmt.inj h
  have lists : S.val.toList=T.val.toList := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j<t
    · have ij := congrArg (fun v : Vector (Option A) t => v[j]) eq
      simpa [slots] using ij
    · have hs := S.property;have ht := T.property
      rw [List.getElem?_eq_none (by simpa using (by omega : S.val.card≤j)),
          List.getElem?_eq_none (by simpa using (by omega : T.val.card≤j))]
  apply Subtype.ext;simpa using congrArg List.toFinset lists

theorem prefix_max_precision {n b : ℕ} (B : ℕ) (q : List (Record n)) (all : ∀x∈q,recordBound B x) :
    let w := (shape (rules n b) q).maximum
    Fits (B+1) w.num.natAbs ∧ Fits (B+1) w.den := by
  induction q using List.reverseRecOn with
  | nil =>
    simp [shape,Fits]
  | append_singleton q x ih =>
    have prior := ih (fun y hy => all y (List.mem_append_left _ hy))
    have next := all x (by simp)
    dsimp only at prior ⊢
    rw [shape_append]
    change (Fits _ (max _ x.weight).num.natAbs ∧ Fits _ (max _ x.weight).den)
    rcases le_total x.weight (shape (rules n b) q).maximum with old | fresh
    · simpa only [max_eq_left old] using prior
    · rw [max_eq_right fresh];unfold Fits;rw [pow_succ]
      have a := next.1;have d := next.2;unfold Fits at a d;omega

end MatchingPTAS.WeightBlocks
