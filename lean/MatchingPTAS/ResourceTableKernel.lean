import MatchingPTAS.ResourceTableFormulas
/-! # Fixed-size arithmetic term of the priced root estimator -/
namespace MatchingPTAS.Resources.QFormula
open LocalPatterns

def tableLeaves (pol : ℕ→ℚ) (D : ℕ) : Finset ℚ :=
  insert (-1) (insert 0 (insert 1 ((Finset.range (D+1)).image pol)))

noncomputable def rawForm {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool)
    (K : ℕ) (S : Finset (Edge n)) : QFormula :=
  fsum (S.powerset.filter (fun q=>q.card≤K)) (fun q=>
    mul (mob q (fun t=>lit (if f t then 1 else 0)))
      (fprod (coveredVertices q) (fun v=>lit (pol (localDegree S v)))))

noncomputable def termForm {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K : ℕ) (S : Finset (Edge n)) : QFormula :=
  mob S (fun t=>mul (rawForm pol f K t) (rawForm pol f K t))

theorem rawForm_eval {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K : ℕ) (S : Finset (Edge n)) :
    (rawForm pol f K S).eval=tableScore pol (fun t=>if f t then 1 else 0) K S := by
  simp only [rawForm,fsum_eval,eval,mob_eval,fprod_eval,tableScore]

theorem termForm_eval {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K : ℕ) (S : Finset (Edge n)) :
    (termForm pol f K S).eval=tableCoeff pol (fun t=>if f t then 1 else 0) K S := by
  simp only [termForm,mob_eval,eval,rawForm_eval,tableCoeff,pow_two]

def rawSize (D : ℕ) := 1+2^D*(mobSize D 1+(1+(2*D)*2)+2)
def tableSize (D : ℕ) := mobSize D (2*rawSize D+1)

theorem rawForm_good {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K D : ℕ) (S : Finset (Edge n)) (size : S.card≤D) :
    Good (tableLeaves pol D) (rawSize D) (rawForm pol f K S) := by
  let A:=tableLeaves pol D
  have z : 0∈A:=by simp [A,tableLeaves]
  have one : 1∈A:=by simp [A,tableLeaves]
  have neg : -1∈A:=by simp [A,tableLeaves]
  have cnt : (S.powerset.filter (fun q=>q.card≤K)).card≤2^D:=(Finset.card_filter_le ..).trans
    (by rw [Finset.card_powerset];exact Nat.pow_le_pow_right (by decide) size)
  have indeg (v : Fin n) : localDegree S v≤D:=(Finset.card_filter_le ..).trans size
  apply (sums_good _ _ A (mobSize D 1+(1+(2*D)*2)+1) (2^D) z one cnt _).1
  intro q hq
  have sq:= (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hq).1)).trans size
  have ma:=mob_good q (fun t=>lit (if f t then 1 else 0)) D 1 A z one neg sq
    (fun t _=>⟨le_rfl,by cases f t <;> simp [allLeaves,z,one]⟩)
  have verts:=(card_coveredVertices_le q).trans (Nat.mul_le_mul_left 2 sq)
  have pr:=(sums_good (coveredVertices q) (fun v=>lit (pol (localDegree S v))) A 1 (2*D)
    z one verts (fun v _=>⟨le_rfl,by
      change pol (localDegree S v)∈tableLeaves pol D
      apply Finset.mem_insert_of_mem;apply Finset.mem_insert_of_mem;apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (indeg v)))⟩)).2
  exact ⟨Nat.add_le_add_right (Nat.add_le_add ma.size pr.size) _,ma.leaves,pr.leaves⟩

theorem termForm_good {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K D : ℕ) (S : Finset (Edge n)) (size : S.card≤D) :
    Good (tableLeaves pol D) (tableSize D) (termForm pol f K S) := by
  let A:=tableLeaves pol D
  apply mob_good S _ D _ A (by simp [A,tableLeaves]) (by simp [A,tableLeaves]) (by simp [A,tableLeaves]) size
  intro t sub
  obtain ⟨len,leaves⟩:=rawForm_good pol f K D t ((Finset.card_le_card sub).trans size)
  refine ⟨?_,leaves,leaves⟩;simp only [nodes];omega

/-- Generated code can carry an unreduced numerator and denominator. Their
width grows additively across the literal syntax tree of a fixed-size
formula, giving an absolute bound for all intermediate arithmetic. -/
structure Frac where
  num : ℤ
  den : ℕ
  pos : 0<den

def wire : QFormula → Frac
  | .lit q => ⟨q.num,q.den,q.den_pos⟩
  | .add lhs rhs =>
    let a:=wire lhs;let b:=wire rhs
    ⟨a.num*b.den+b.num*a.den,a.den*b.den,Nat.mul_pos a.pos b.pos⟩
  | .mul lhs rhs =>
    let a:=wire lhs;let b:=wire rhs
    ⟨a.num*b.num,a.den*b.den,Nat.mul_pos a.pos b.pos⟩

theorem wire_eval (e : QFormula) : ((wire e).num:ℚ)/(wire e).den=e.eval := by
  induction e with
  | lit q=>exact q.num_div_den
  | add x y ix iy=>rw [eval,←ix,←iy];dsimp only [wire];push_cast
                   field_simp [Nat.ne_of_gt (wire x).pos,Nat.ne_of_gt (wire y).pos]
  | mul x y ix iy=>rw [eval,←ix,←iy];dsimp only [wire];push_cast
                   field_simp [Nat.ne_of_gt (wire x).pos,Nat.ne_of_gt (wire y).pos]

def bounded (L : ℕ) (q : Frac) := q.num.natAbs≤2^L ∧ q.den≤2^L

def validWire (w : ℕ) : QFormula→Prop
  | .lit q=>bounded w (wire (.lit q))
  | .add x y=>bounded w (wire (.add x y)) ∧ validWire w x ∧ validWire w y
  | .mul x y=>bounded w (wire (.mul x y)) ∧ validWire w x ∧ validWire w y

private theorem valid_mono (e : QFormula) {u v : ℕ} (h : u≤v) (ok : validWire u e) : validWire v e := by
  have aux (q : Frac) (x : bounded u q) : bounded v q:=⟨x.1.trans (Nat.pow_le_pow_right (by decide) h),x.2.trans (Nat.pow_le_pow_right (by decide) h)⟩
  induction e with
  | lit q=>exact aux _ ok
  | add x y ix iy | mul x y ix iy=>exact ⟨aux _ ok.1,ix ok.2.1,iy ok.2.2⟩

private theorem valid_top (e : QFormula) {u} (ok : validWire u e) : bounded u (wire e) := by
  cases e with
  | lit _=>exact ok
  | add _ _ | mul _ _=>exact ok.1

theorem internal_words (e : QFormula) (u : ℕ) (leaves : e.allLeaves (fun q=>bounded u (wire (.lit q)))) :
    validWire ((u+1)*e.nodes) e := by
  induction e with
  | lit q=>exact valid_mono (.lit q) (by simp [nodes]) leaves
  | add x y ix iy | mul x y ix iy=>
    have xOk:=ix leaves.1;have yOk:=iy leaves.2
    let a:=(u+1)*x.nodes;let b:=(u+1)*y.nodes;let W:=(u+1)*(x.nodes+y.nodes+1)
    have xa : a≤W:=by dsimp [a,W];nlinarith
    have yb : b≤W:=by dsimp [b,W];nlinarith
    have pw : 2^(a+b+1)≤2^W := Nat.pow_le_pow_right (by decide) (by dsimp [a,b,W];nlinarith)
    obtain ⟨xn,xd⟩:=valid_top x xOk;obtain ⟨yn,yd⟩:=valid_top y yOk
    change (wire x).num.natAbs≤2^a at xn;change (wire y).num.natAbs≤2^b at yn
    change (wire x).den≤2^a at xd;change (wire y).den≤2^b at yd
    have mulb {s t : ℕ} (S : s≤2^a) (T : t≤2^b) : s*t≤2^a*2^b:=Nat.mul_le_mul S T
    have high : 2^a*2^b*2≤2^W:=by simpa [pow_add] using pw
    refine ⟨⟨?_,?_⟩,valid_mono _ xa xOk,valid_mono _ yb yOk⟩
    all_goals simp only [wire,Int.natAbs_mul,Int.natAbs_natCast]
    all_goals first | apply (Int.natAbs_add_le ..).trans | skip
    all_goals try simp only [Int.natAbs_mul,Int.natAbs_natCast]
    all_goals change _≤2^W
    all_goals nlinarith only [high,mulb xn yd,mulb xd yn,mulb xn yn,mulb xd yd]

end MatchingPTAS.Resources.QFormula
