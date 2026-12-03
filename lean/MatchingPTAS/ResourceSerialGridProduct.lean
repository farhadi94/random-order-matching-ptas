import MatchingPTAS.ResourceSerialNormalize
import MatchingPTAS.ResourceSerialPower
import MatchingPTAS.ResourceScoreGrid
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

namespace MatchingPTAS.Resources.Serial

def canonicalFactor {w} (amountN amountD degreeN degreeD c : Word w) : WithGates (Word w) :=
  let a:=shortProduct amountN degreeD
  let b:=shortProduct amountD degreeN
  let h:=normalizeWords a.result b.result
  let z:=shortProduct h.result.2 c
  ⟨z.result,a.gates+b.gates+h.gates+z.gates⟩

theorem canonical_factor {w} (a b d e c : Word w) (value : ℚ) (positive:0<val b*val d)
    (eq:value=((val a*val e:ℕ):ℚ)/((val b*val d:ℕ):ℚ))
    (small:val a*val e<2^w) (room:val b*val d<2^w) (fit:value.den*val c<2^w) :
    let z:=canonicalFactor a b d e c
    val z.result=value.den*val c ∧
      z.gates≤3*(w*(10*(w+w)))+((2*w+1)*(6*w+w*(6*(w+1)))+2*(w*(6*(w+1)))) := by
  obtain ⟨nt,nc⟩:=short_product a e small
  obtain ⟨dt,dc⟩:=short_product b d room
  have p:0<val (shortProduct b d).result:=dt.symm ▸ positive
  obtain ⟨_,den,hc⟩:=normalize_words (shortProduct a e).result (shortProduct b d).result p
  rw [dt,nt,←eq] at den
  have ⟨ct,cc⟩:=short_product (normalizeWords (shortProduct a e).result (shortProduct b d).result).result.2 c
    (by rw [den];exact fit)
  refine ⟨ct.trans (by rw [den]),?_⟩
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add nc dc) hc) cc).trans_eq (by ring)

/-- A left-to-right product on an immutable public table. One fixed-size
accumulator, one factor and the multiplier's scratch are live. -/
def factorFold {E : Type} {w} (factor : E→WithGates (Word w)) : List E→Word w→WithGates (Word w)
  | [],a=>⟨a,0⟩
  | e::es,a=>
    let d:=factor e
    let p:=shortProduct a d.result
    let done:=factorFold factor es p.result
    ⟨done.result,d.gates+p.gates+done.gates⟩

theorem factor_fold {E : Type} {w} (factor : E→WithGates (Word w)) (f : E→ℕ) (fee : ℕ)
    (es : List E) (a : Word w) (data:∀e∈es,0<f e ∧ val (factor e).result=f e ∧ (factor e).gates≤fee)
    (fit:val a*(es.map f).prod<2^w) :
    let r:=factorFold factor es a
    val r.result=val a*(es.map f).prod ∧ r.gates≤es.length*(fee+w*(10*(w+w))) := by
  induction es generalizing a with
  | nil=>simp [factorFold]
  | cons e es ih=>
    obtain ⟨_,v,g⟩:=data e (by simp)
    have rest : ∀z∈es,0<f z ∧ val (factor z).result=f z ∧ (factor z).gates≤fee:=fun z hz=>data z (by simp [hz])
    have positive : 0<(es.map f).prod:=by
      apply List.prod_pos
      intro x hx;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx;exact (rest y hy).1
    simp only [List.map_cons,List.prod_cons,←Nat.mul_assoc] at fit
    have room:val a*val (factor e).result<2^w:=by rw [v];exact (Nat.le_mul_of_pos_right _ positive).trans_lt fit
    obtain ⟨pv,pg⟩:=short_product a (factor e).result room
    obtain ⟨ans,h⟩:=ih (shortProduct a (factor e).result).result rest (by rw [pv,v];exact fit)
    refine ⟨ans.trans (by simp [pv,v,Nat.mul_assoc]),?_⟩
    change (factor e).gates+(shortProduct a (factor e).result).gates+_≤(es.length+1)*_
    exact (Nat.add_le_add (Nat.add_le_add g pg) h).trans_eq (by ring)

end MatchingPTAS.Resources.Serial

namespace MatchingPTAS.Resources.Serial

def configuredFactors {k} (g : Fin k→Geometry) (group : Fin k→Fin k) :=
  (List.finRange k).flatMap (fun j=>(List.range (g (group j)).stages).map (fun i=>(j,i)))

theorem actual_grid_product {k w} (g : Fin k→Geometry) (ker : Fin k→ScoreKernel) (group : Fin k→Fin k)
    (factor : (Fin k×ℕ)→WithGates (Word w)) (fee : ℕ) (common:∀j,0<(ker j).common)
    (small:(gridFactors g ker group).prod<2^w)
    (valid:∀j i,i<(g (group j)).stages→val (factor (j,i)).result=((g (group j)).size i).den*(ker j).common ∧
      (factor (j,i)).gates≤fee) (S : ℕ) (stage:∀j,(g (group j)).stages≤S) :
    let result:=factorFold factor (configuredFactors g group) (fromNat w 1)
    val result.result=(gridFactors g ker group).prod ∧ result.gates≤k*S*(fee+w*(10*(w+w))) := by
  let f:=fun (z : Fin k×ℕ)=>((g (group z.1)).size z.2).den*(ker z.1).common
  let xs:=configuredFactors g group
  have eq:xs.map f=gridFactors g ker group:=by simp [xs,configuredFactors,gridFactors,List.map_flatMap,List.map_map,Function.comp_def,f]
  have data(z)(hz:z∈xs) : 0<f z ∧ val (factor z).result=f z ∧ (factor z).gates≤fee:=by
    obtain ⟨j,_,mem⟩:=List.mem_flatMap.mp hz
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp mem
    exact ⟨Nat.mul_pos (Rat.den_pos _) (common j),valid j i (List.mem_range.mp hi)⟩
  have pos : 0<(xs.map f).prod:=by
    apply List.prod_pos;intro y hy;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy;exact (data z hz).1
  rw [eq] at pos
  have start:1<2^w:=lt_of_le_of_lt (show 1≤(gridFactors g ker group).prod from pos) small
  have v:=fromNat_val w 1 start
  obtain ⟨val_,work⟩:=factor_fold factor f fee xs (fromNat w 1) data (by rw [v,Nat.one_mul,eq];exact small)
  have len : xs.length≤k*S:=by
    have bound:=gridFactors_length g ker group S stage
    rwa [←eq,List.length_map] at bound
  exact ⟨val_.trans (by rw [v,Nat.one_mul,eq]),work.trans (Nat.mul_le_mul_right _ len)⟩

end MatchingPTAS.Resources.Serial
