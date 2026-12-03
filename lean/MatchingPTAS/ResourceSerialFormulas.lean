import MatchingPTAS.ResourceTableKernel
import MatchingPTAS.ResourceSerialROM

/-! # Exact bounded Boolean evaluation of the physical coefficient formulas
The whole inclusion-exclusion coefficient is a bounded public-shape formula.
During training each leaf supplies its measured test bit or a public rational
literal. Signed numerator and denominator pairs have fixed precision in each
individual slot recipe, even before cancellations. -/
namespace MatchingPTAS.Resources.Serial
open QFormula

def tripleWidth (p : ℕ) := (p+p)+p

def fractionBits (p : ℕ) (n : ℤ) (d : ℕ) : Word (tripleWidth p) :=
  join (fromNat p n.toNat) (join (fromNat p (-n).toNat) (fromNat p d))

def fractionFields (p : ℕ) (x : Word (tripleWidth p)) : ℤ×ℕ :=
  let l:=splitWord (p+p) p x
  let r:=splitWord p p l.2
  ((val l.1:ℤ)-(val r.1:ℤ),val r.2)

theorem fraction_fields (p : ℕ) (n : ℤ) (d : ℕ) (numer : n.natAbs<2^p) (denom : d<2^p) :
    fractionFields p (fractionBits p n d)=(n,d) := by
  have a : n.toNat<2^p:=by omega
  have b : (-n).toNat<2^p:=by omega
  simp only [fractionFields,fractionBits,split_join,fromNat_val _ _ a,fromNat_val _ _ b,fromNat_val _ _ denom]
  congr 1;omega

def arithmeticROM (p : ℕ) (times : Bool) :=
  let d:=tripleWidth p
  makeROM (d+d) (fun x=>
    let g:=splitWord d d x;let a:=fractionFields p g.1;let b:=fractionFields p g.2
    fractionBits p (if times then a.1*b.1 else a.1*b.2+b.1*a.2) (a.2*b.2))

def formulaBits (p : ℕ) : QFormula→WithGates (Word (tripleWidth p))
  | .lit q=>⟨fractionBits p q.num q.den,0⟩
  | .add x y=>let a:=formulaBits p x;let b:=formulaBits p y
              let z:=readROM (arithmeticROM p false) (join a.result b.result)
              ⟨z.result,a.gates+b.gates+z.gates⟩
  | .mul x y=>let a:=formulaBits p x;let b:=formulaBits p y
              let z:=readROM (arithmeticROM p true) (join a.result b.result)
              ⟨z.result,a.gates+b.gates+z.gates⟩

def formulaGate (p : ℕ) := 2^(tripleWidth p+tripleWidth p)*(4*tripleWidth p)

private theorem binary_formula (p : ℕ) (op : Bool) (a b : Word (tripleWidth p)) :
    let z:=readROM (arithmeticROM p op) (join a b)
    let l:=fractionFields p a;let r:=fractionFields p b
    z.result=fractionBits p (if op then l.1*r.1 else l.1*r.2+r.1*l.2) (l.2*r.2) ∧
    z.gates≤formulaGate p := by
  let f:=fun x=>let g:=splitWord (tripleWidth p) (tripleWidth p) x
                let l:=fractionFields p g.1;let r:=fractionFields p g.2
                fractionBits p (if op then l.1*r.1 else l.1*r.2+r.1*l.2) (l.2*r.2)
  obtain ⟨eq,c⟩:=rom_exact f (join a b)
  refine ⟨by simpa only [arithmeticROM,f,split_join] using eq,?_⟩
  change (readROM (makeROM _ f) _).gates≤_
  exact (Nat.le_add_right ..).trans c.le

set_option maxHeartbeats 600000 in
theorem formula_bits (w : ℕ) (e : QFormula) (precision : validWire w e) :
    let job:=formulaBits (w+1) e
    fractionFields (w+1) job.result=((wire e).num,(wire e).den) ∧
    job.gates≤e.nodes*formulaGate (w+1) := by
  have fits (s : Frac) (b : bounded w s) : s.num.natAbs<2^(w+1) ∧ s.den<2^(w+1):=by
    have extra : 2^w <2^(w+1):=by rw [pow_succ];have:=Nat.two_pow_pos w;omega
    exact ⟨b.1.trans_lt extra,b.2.trans_lt extra⟩
  induction e with
  | lit x=>
    obtain ⟨n,d⟩:=fits _ precision
    exact ⟨fraction_fields (w+1) _ _ n d,Nat.zero_le _⟩
  | add x y lx ly=>
    obtain ⟨root,px,py⟩:=precision
    obtain ⟨ex,cx⟩:=lx px
    obtain ⟨ey,cy⟩:=ly py
    obtain ⟨n,d⟩:=fits _ root
    obtain ⟨br,bc⟩:=binary_formula (w+1) false (formulaBits (w+1) x).result (formulaBits (w+1) y).result
    simp only [formulaBits,nodes]
    constructor
    · rw [br,ex,ey]
      exact fraction_fields _ _ _ n d
    · rw [Nat.add_mul,Nat.add_mul,one_mul]
      exact Nat.add_le_add (Nat.add_le_add cx cy) bc
  | mul x y lx ly=>
    obtain ⟨root,px,py⟩:=precision
    obtain ⟨ex,cx⟩:=lx px
    obtain ⟨ey,cy⟩:=ly py
    obtain ⟨n,d⟩:=fits _ root
    obtain ⟨br,bc⟩:=binary_formula (w+1) true (formulaBits (w+1) x).result (formulaBits (w+1) y).result
    simp only [formulaBits,nodes]
    constructor
    · rw [br,ex,ey]
      exact fraction_fields _ _ _ n d
    · rw [Nat.add_mul,Nat.add_mul,one_mul]
      exact Nat.add_le_add (Nat.add_le_add cx cy) bc

end MatchingPTAS.Resources.Serial
