import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourceSerialMatching
import MatchingPTAS.ResourceSerialValue
import MatchingPTAS.ResourceGridScratch

/-! # Boolean evaluation of a full projected-price step
The only lookup tables hold public scalar operations on fixed-width words.
A step scans the D actual sparse support edges. Vertex comparisons and
recursive reads of the neighbor's old price, archived unit weights and
accumulator additions all contribute to the bound. -/
namespace MatchingPTAS.Resources.Serial
open Price Improvement

def deficit (V w y z : ℕ) := w*V-y-z

def clampPrice (W Q S M K V y load : ℕ) :=
  (min ((W:ℤ)*(V*Q^2:ℕ)) (max ((y:ℤ)*Q^2-S*((Q:ℤ)*V+M*y-K*load)) 0)).toNat

def gridTerm {n k cap a u} (ids : n≤2^a) (bank : Bank n k cap) (units : Record n→ℕ)
    (y : Fin n→WithGates (Word u)) (V : ℕ) (root : Fin n) (center : Word u) (e : Edge n) : WithGates ℕ :=
  let l:=vertexEq ids e.lo root
  let r:=vertexEq ids e.hi root
  let use:=gOr l.result r.result
  if use.result then
    let next:=y (if l.result then e.hi else e.lo)
    let rw:=bankValue ids bank units e
    let d:=readROM (rom3 (o:=u) (deficit V)) (join (fromNat u rw.result) (join center next.result))
    ⟨val d.result,l.gates+r.gates+use.gates+next.gates+rw.gates+d.gates⟩
  else ⟨0,l.gates+r.gates+use.gates⟩

def romCost (u : ℕ) := 2^((u+u)+u)*(4*u)

def termCost (k cap a u P : ℕ) := 6*a+1+P+k*cap*(6*a)+romCost u

theorem grid_term {n k cap a u} (ids : n≤2^a) (bank : Bank n k cap) (units : Record n→ℕ)
    (y : Fin n→WithGates (Word u)) (V W P : ℕ) (root : Fin n) (center : Word u) (e : Edge n)
    (size : retainedWeight bank units e≤W) (fit : W<2^u) (range : W*V<2^u)
    (prior : ∀x,(y x).gates≤P) :
    let inside:=e.lo=root ∨ e.hi=root
    let wt:=retainedWeight bank units e
    let g:=gridTerm ids bank units y V root center e
    g.result=(if inside then deficit V wt (val center) (val (y (otherEndpoint root e)).result) else 0) ∧
    g.result≤W*V ∧ g.gates≤termCost k cap a u P := by
  intro inside wt g
  obtain ⟨lhs,lc⟩:=vertex_eq ids e.lo root
  obtain ⟨rhs,rc⟩:=vertex_eq ids e.hi root
  let use:=gOr (vertexEq ids e.lo root).result (vertexEq ids e.hi root).result
  have logic : use.result=decide inside:=by simp [use,gOr,lhs,rhs,inside]
  by_cases sel:inside
  · have neighbour : (if (vertexEq ids e.lo root).result then e.hi else e.lo)=otherEndpoint root e:=by simp [lhs,otherEndpoint]
    obtain ⟨wv,wc⟩:=bank_value ids bank units e
    let w:=fromNat u (bankValue ids bank units e).result
    let p:=y (otherEndpoint root e)
    have rawFit : (bankValue ids bank units e).result<2^u:=by rw [wv];exact size.trans_lt fit
    have rep : val w=wt:=(fromNat_val _ _ rawFit).trans wv
    have dr : deficit V (val w) (val center) (val p.result)≤W*V:=by
      unfold deficit; rw [rep];exact (Nat.sub_le ..).trans ((Nat.sub_le ..).trans (Nat.mul_le_mul_right _ size))
    obtain ⟨valEq,dc⟩:=rom_three (o:=u) (deficit V) w center p.result (dr.trans_lt range)
    have t : use.result=true:=by simp [logic,sel]
    have result : g=⟨val (readROM (rom3 (o:=u) (deficit V)) (join w (join center p.result))).result,
          (vertexEq ids e.lo root).gates+(vertexEq ids e.hi root).gates+use.gates+p.gates+
          (bankValue ids bank units e).gates+(readROM (rom3 (o:=u) (deficit V)) (join w (join center p.result))).gates⟩:=by
      simp only [g,gridTerm]
      rw [show (gOr (vertexEq ids e.lo root).result (vertexEq ids e.hi root).result).result=true from t]
      simp only [if_true,neighbour]
      rfl
    rw [result];simp only [if_pos sel]
    refine ⟨by simpa only [rep] using valEq, valEq.le.trans dr,?_⟩
    have yp:=prior (otherEndpoint root e)
    change p.gates≤P at yp
    change _≤2^((u+u)+u)*(4*u) at dc
    change (vertexEq ids e.lo root).gates+(vertexEq ids e.hi root).gates+1+p.gates+
       (bankValue ids bank units e).gates+_≤_
    unfold termCost romCost
    omega
  · have t : use.result=false:=by simp [logic,sel]
    have gone : g=⟨0,(vertexEq ids e.lo root).gates+(vertexEq ids e.hi root).gates+1⟩:=by
      simp only [g,gridTerm]
      rw [show (gOr (vertexEq ids e.lo root).result (vertexEq ids e.hi root).result).result=false from t]
      rfl
    rw [gone];simp only [if_neg sel,le_refl,Nat.zero_le,true_and]
    unfold termCost;omega

end MatchingPTAS.Resources.Serial
