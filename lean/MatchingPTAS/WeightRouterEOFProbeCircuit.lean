import MatchingPTAS.ResourceScratchPool
import MatchingPTAS.ResourceSerialEOF
import MatchingPTAS.ResourceSerialLoopRegister
import MatchingPTAS.WeightRouterEOFBuffers
-- BEGIN WeightRouterEOFProbe

/-! Actual membership scans touch only the vertex IDs of the current region.
The total number of elementary Boolean outputs in one complete local test
is linear in the size of the flat archive for a fixed search radius. -/
namespace MatchingPTAS.Resources.Serial
open Improvement

private theorem read_region_vertex {n v} (ids : n≤2^v) (x : Vertices n) (a : Fin n) :
    ((readVertex ids x a).result=true ↔ a∈x.rows) ∧ (readVertex ids x a).gates≤x.rows.length*(3*v) := by
  have code (b : Fin n) : val (vertexKey ids b)=b.val:=fromNat_val _ _ (b.isLt.trans_le ids)
  obtain ⟨semantic,bound⟩:=find_spec (vertexKey ids a) (vertexKey ids) x.rows 0
  simp_rw [code] at semantic
  constructor
  · change (find _ _ _ _).result.isSome=true ↔ _
    rw [semantic,List.find?_isSome];simp
    exact ⟨fun ⟨x,hx,h⟩=>(Fin.ext h : x=a) ▸ hx,fun ha=>⟨a,ha,rfl⟩⟩
  · simpa [readVertex] using bound

private theorem filter_region {n v} (ids : n≤2^v) (seen : Vertices n) (xs acc : List (Edge n)) (spent : ℕ) :
    (filterRows ids seen xs acc spent).result=acc.reverse++
      xs.filter (fun e=>decide (e.lo∈seen.rows.toFinset ∧ e.hi∈seen.rows.toFinset)) ∧
    (filterRows ids seen xs acc spent).gates≤spent+xs.length*(2*(seen.rows.length*(3*v))+1) := by
  induction xs generalizing acc spent with
  | nil=>simp [filterRows]
  | cons e xs ih=>
    obtain ⟨left,lc⟩:=read_region_vertex ids seen e.lo
    obtain ⟨right,rc⟩:=read_region_vertex ids seen e.hi
    have eq : ((readVertex ids seen e.lo).result && (readVertex ids seen e.hi).result)=
        decide (e.lo∈seen.rows.toFinset ∧ e.hi∈seen.rows.toFinset):=by
      apply Bool.eq_iff_iff.mpr;simp [left,right]
    simp only [filterRows,gAnd,eq]
    obtain ⟨out,c⟩:=ih (if decide (e.lo∈seen.rows.toFinset ∧ e.hi∈seen.rows.toFinset) then e::acc else acc)
      (spent+(readVertex ids seen e.lo).gates+(readVertex ids seen e.hi).gates+1)
    constructor
    · rw [out,List.filter_cons]
      cases h:decide (e.lo∈seen.rows.toFinset ∧ e.hi∈seen.rows.toFinset) <;> simp [h]
    · refine c.trans ?_;rw [List.length_cons,Nat.add_mul];omega

private theorem inside_region {n v} (ids : n≤2^v) (B : Finset (Edge n)) (s : Finset (Fin n)) :
    (insideRows ids B s).result=inducedEdges B s ∧
    (insideRows ids B s).gates≤B.card*(2*(s.card*(3*v))+1) := by
  obtain ⟨out,cost⟩:=filter_region ids (vertexRows s) (edgeArray B) [] 0
  constructor
  · ext e;simp [insideRows,out,inducedEdges]
  · simpa [insideRows,vertexRows] using cost

private theorem sparse_closure {n v} (ids : n≤2^v) (M : Finset (Edge n)) (s : Finset (Fin n)) :
    (closure ids M s).result=closedArray M s ∧ (closure ids M s).gates≤M.card*(2*(s.card*(3*v))+2) := by
  let f:=fun e : Edge n=>
    let a:=readVertex ids (vertexRows s) e.lo;let b:=readVertex ids (vertexRows s) e.hi
    let cross:=gXor a.result b.result;let ok:=gNot cross.result
    WithGates.mk ok.result (a.gates+b.gates+cross.gates+ok.gates)
  have touch (u : Fin n) : (readVertex ids (vertexRows s) u).result=decide (u∈s):=by
    apply Bool.eq_iff_iff.mpr
    simpa [vertexRows] using (read_region_vertex ids (vertexRows s) u).1
  have eq (e : Edge n) : (f e).result=decide (e.lo∈s ↔ e.hi∈s):=by
    by_cases a:e.lo∈s <;> by_cases b:e.hi∈s <;> simp [f,gXor,gNot,touch,a,b]
  have cap (e : Edge n) : (f e).gates≤2*(s.card*(3*v))+2:=by
    have a:=(read_region_vertex ids (vertexRows s) e.lo).2;have b:=(read_region_vertex ids (vertexRows s) e.hi).2
    simp only [vertexRows,Finset.length_sort] at a b
    simp only [f,gNot,gXor,vertexRows];omega
  obtain ⟨vals,cost⟩:=check_all f (edgeArray M) 0 _ (fun e _=>cap e)
  constructor
  · apply Bool.eq_iff_iff.mpr;change (checkAll f (edgeArray M) 0).result=true ↔ _
    rw [vals,closedArray_spec,List.all_eq_true];simp [eq]
  · simpa [closure,f] using cost

theorem bounded_region_probe {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u W L H : ℕ) (B M : Finset (Edge n)) (s : Finset (Fin n)) (regionSize : s.card≤L)
    (bc : B.card≤H) (mc : M.card≤H) (weights : ∀e,retainedWeight bank unit e≤W)
    (fits : L^2*W<2^u) :
    (regionCheck ids bank unit u B M s).result=checkRegion B M (retainedWeight bank unit) s ∧
    (regionCheck ids bank unit u B M s).gates≤probeGates s.card k cap v u L H := by
  let a:=insideRows ids B s;let b:=insideRows ids M s
  let opt:=localSolve ids bank unit u a.result
  obtain ⟨close,closeCost⟩:=sparse_closure ids M s
  obtain ⟨sa,ca⟩:=inside_region ids B s;obtain ⟨sb,cb⟩:=inside_region ids M s
  change a.result=_ at sa;change b.result=_ at sb
  have lim (G : Finset (Edge n)) : (inducedEdges G s).card≤L^2:=(induced_card ..).trans (Nat.pow_le_pow_left regionSize _)
  have smallA : a.result.card≤L^2:=sa ▸ lim B
  have smallB : b.result.card≤L^2:=sb ▸ lim M
  obtain ⟨eq,oc⟩:=local_search ids bank unit u W a.result weights ((Nat.mul_le_mul_right _ smallA).trans_lt fits)
  change opt.result=_ at eq;change opt.gates≤_ at oc
  have smallOpt : opt.result.card≤L^2:=by rw [eq,fastOpt_eq];exact (Finset.card_le_card (localOpt_spec _ _).1.1).trans smallA
  obtain ⟨p,pc⟩:=retained_value (u:=u) ids bank unit b.result W (fun e _=>weights e) ((Nat.mul_le_mul_right _ smallB).trans_lt fits)
  obtain ⟨q,qc⟩:=retained_value (u:=u) ids bank unit opt.result W (fun e _=>weights e) ((Nat.mul_le_mul_right _ smallOpt).trans_lt fits)
  change val (setValue ids bank unit u b.result).result=_ at p
  change val (setValue ids bank unit u opt.result).result=_ at q
  change (setValue ids bank unit u b.result).gates≤_ at pc;change (setValue ids bank unit u opt.result).gates≤_ at qc
  obtain ⟨compare,cc⟩:=below_spec (setValue ids bank unit u b.result).result (setValue ids bank unit u opt.result).result
  rw [p,q] at compare
  constructor
  · change ((closure ids M s).result && (below _ _).result)=_
    rw [close,compare,eq,sa,sb];rfl
  · have r0:=closeCost.trans (Nat.mul_le_mul_right _ mc)
    have r1:=ca.trans (Nat.mul_le_mul_right _ bc);have r2:=cb.trans (Nat.mul_le_mul_right _ mc)
    have r3:=pc.trans (Nat.mul_le_mul_right _ smallB);have r4:=qc.trans (Nat.mul_le_mul_right _ smallOpt)
    have mask : maskGates k cap u v a.result.card≤maskGates k cap u v (L^2):=by unfold maskGates;gcongr
    have optCost:=oc.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) smallA) mask)
    change (closure ids M s).gates+a.gates+b.gates+opt.gates+(setValue ids bank unit u b.result).gates+
      (setValue ids bank unit u opt.result).gates+(below _ _).gates+1≤_
    change a.gates≤_ at r1;change b.gates≤_ at r2
    rw [cc];unfold probeGates;nlinarith only [r0,r1,r2,optCost,r3,r4]

theorem bounded_region_install {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u W L H : ℕ) (B M : Finset (Edge n)) (s : Finset (Fin n)) (regionSize : s.card≤L)
    (bc : B.card≤H) (weights : ∀e,retainedWeight bank unit e≤W) (fits : L^2*W<2^u) :
    (gainRows ids bank unit u B M s).result=fastInstall B M (retainedWeight bank unit) s ∧
    (gainRows ids bank unit u B M s).gates≤probeGates s.card k cap v u L H := by
  let a:=insideRows ids B s
  obtain ⟨eq,c⟩:=inside_region ids B s
  change a.result=_ at eq
  have small : a.result.card≤L^2:=by rw [eq];exact (induced_card ..).trans (Nat.pow_le_pow_left regionSize _)
  obtain ⟨out,co⟩:=local_search ids bank unit u W a.result weights ((Nat.mul_le_mul_right _ small).trans_lt fits)
  change (localSolve ids bank unit u a.result).result=_ at out
  change (localSolve ids bank unit u a.result).gates≤_ at co
  have inc:=c.trans (Nat.mul_le_mul_right _ bc)
  have bound : maskGates k cap u v a.result.card≤maskGates k cap u v (L^2):=by unfold maskGates;gcongr
  have rest:=co.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small) bound)
  refine ⟨?_,?_⟩
  · change _ ∪ (localSolve ids bank unit u a.result).result=_
    rw [out,eq];rfl
  · change a.gates+(localSolve ids bank unit u a.result).gates≤_
    change a.gates≤_ at inc
    have twice:=Nat.mul_le_mul_right (2*(s.card*(3*v))+1) (show H≤2*H by omega)
    apply (Nat.add_le_add (inc.trans twice) rest).trans;unfold probeGates;omega

theorem flat_probe_bound (L m v u : ℕ) :
    probeGates L 1 m v u L m ≤ 100*(2^(L^2)+1)*(L+1)^5*(m+1)*(v+u+1) := by
  simp only [probeGates,maskGates,Nat.one_mul]
  generalize 2^(L^2)=k
  ring_nf
  omega

end MatchingPTAS.Resources.Serial


-- BEGIN WeightRouterEOFWires

/-! Values on the output wires of each gate in an actual equality,
ripple-carry sum, strict comparison, and short-circuit search. No
wires are allocated to unvisited records. -/
namespace MatchingPTAS.Resources.Serial
namespace ProbeWires

def same : {w:ℕ}→Word w→Word w→List Bool
  | _,.nil,.nil=>[]
  | _,.bit x xs,.bit y ys=>
    let different:=(gXor x y).result
    let one:=(gNot different).result
    [different,one]++same xs ys++[(gAnd one (equal xs ys).result).result]

@[simp] theorem same_len {w:ℕ} (x y:Word w) : (same x y).length=(equal x y).gates:=by
  induction x with
  | nil=>cases y;rfl
  | bit a x ih=>cases y with | bit b y=>simp [same,equal,ih,gXor,gNot,gAnd] <;> omega

def cell (x y c:Bool) :=
  let p:=(gXor x y).result
  let s:=(gXor p c).result
  let a:=(gAnd x y).result
  let b:=(gAnd p c).result
  [p,s,a,b,(gOr a b).result]

def add : {w:ℕ}→Word w→Word w→Bool→List Bool
  | _,.nil,.nil,_=>[]
  | _,.bit x xs,.bit y ys,c=>cell x y c++add xs ys (adder x y c).result.2

@[simp] theorem add_len {w:ℕ} (x y:Word w) (c:Bool) : (add x y c).length=(plus x y c).gates:=by
  induction x generalizing c with
  | nil=>cases y;rfl
  | bit a x ih=>cases y with | bit b y=>simp [add,cell,plus,ih,adder,gXor,gAnd,gOr] <;> omega

def flip : {w:ℕ}→Word w→List Bool
  | _,.nil=>[]
  | _,.bit b rest=>(gNot b).result::flip rest

@[simp] theorem flip_len {w:ℕ} (x:Word w) : (flip x).length=(complement x).gates:=by
  induction x with
  | nil=>rfl
  | bit b x ih=>simp [flip,complement,gNot,ih] <;> omega

def ltBits {w:ℕ} (x y:Word w) :=
  flip y++add x (complement y).result true++[(gNot (difference x y).result.2).result]

@[simp] theorem lt_len {w:ℕ} (x y:Word w) : (ltBits x y).length=(below x y).gates:=by
  simp [ltBits,below,difference,gNot,Nat.add_assoc]

def seekKey {α:Type} {w:ℕ} (q:Word w) (key:α→Word w) : List α→List Bool
  | []=>[]
  | x::xs=>same (key x) q ++ if (equal (key x) q).result then [] else seekKey q key xs

@[simp] theorem seekKey_len {α:Type} {w:ℕ} (q:Word w) (key:α→Word w) (xs:List α) (paid:ℕ) :
    paid+(seekKey q key xs).length=(find q key xs paid).gates:=by
  induction xs generalizing paid with
  | nil=>simp [seekKey,find]
  | cons r rs ih=>
    simp only [seekKey,find,List.length_append,same_len]
    split <;> simp only [List.length_nil,Nat.add_zero,←Nat.add_assoc] <;> first | rfl | apply ih

def member {n v:ℕ} (ids:n≤2^v) (xs:Vertices n) (a:Fin n) :=
  seekKey (vertexKey ids a) (vertexKey ids) xs.rows

@[simp] theorem member_len {n v:ℕ} (ids:n≤2^v) (xs:Vertices n) (a:Fin n) :
    (member ids xs a).length=(readVertex ids xs a).gates:=by
  simpa only [member,readVertex,Nat.zero_add] using seekKey_len (vertexKey ids a) (vertexKey ids) xs.rows 0

def all {α:Type} (test:α→WithGates Bool) (bits:α→List Bool) : List α→List Bool
  | []=>[]
  | x::xs=>bits x++if (test x).result then all test bits xs else []

theorem all_len {α:Type} (test:α→WithGates Bool) (bits:α→List Bool) (size:∀x,(bits x).length=(test x).gates)
    (xs:List α) (paid:ℕ) : paid+(all test bits xs).length=(checkAll test xs paid).gates:=by
  induction xs generalizing paid with
  | nil=>simp [all, checkAll]
  | cons x xs ih=>
    simp only [all,checkAll,List.length_append,size]
    split <;> simp only [List.length_nil,Nat.add_zero,←Nat.add_assoc] <;> first | rfl | apply ih

end ProbeWires
end MatchingPTAS.Resources.Serial



-- BEGIN WeightRouterEOFProbeWires
/-! Concrete Boolean wire transcripts for an entire archive region
probe. The inputs (record and membership arrays, visited endpoint IDs,
and subset counters) remain separate from these one-bit gate outputs. -/
namespace MatchingPTAS.Resources.Serial.ProbeWires
open Finset Improvement
variable {n k cap v:ℕ}

def compatibleBits (ids:n≤2^v) (e f:Edge n) :=
  let a:=vertexKey ids e.lo;let b:=vertexKey ids e.hi
  let x:=vertexKey ids f.lo;let y:=vertexKey ids f.hi
  let ll:=(equal a x).result;let lh:=(equal a y).result
  let hl:=(equal b x).result;let hh:=(equal b y).result
  let ident:=ll&&hh;let left:=ll||lh;let right:=hl||hh;let clash:=left||right;let free:=!clash
  same a x++same a y++same b x++same b y++[ident,left,right,clash,free,ident||free]

@[simp] theorem compatible_len (ids:n≤2^v) (e f:Edge n) :
    (compatibleBits ids e f).length=(edgeCompatible ids e f).gates:=by
  simp [compatibleBits,edgeCompatible,vertexEq,gAnd,gOr,gNot] <;> omega

def validMatching (ids:n≤2^v) (S:Finset (Edge n)) :=
  let xs:=edgeArray S
  let test:=fun e=>checkAll (edgeCompatible ids e) xs 0
  all test (fun e=>all (edgeCompatible ids e) (compatibleBits ids e) xs) xs

@[simp] theorem valid_len (ids:n≤2^v) (S:Finset (Edge n)) :
    (validMatching ids S).length=(matchingCheck ids S).gates:=by
  let xs:=edgeArray S
  let test:=fun e=>checkAll (edgeCompatible ids e) xs 0
  let bs:=fun e=>all (edgeCompatible ids e) (compatibleBits ids e) xs
  have each (e:Edge n):(bs e).length=(test e).gates:=by
    simpa only [Nat.zero_add] using all_len (edgeCompatible ids e) (compatibleBits ids e) (compatible_len ids e) xs 0
  simpa only [validMatching,matchingCheck,test,bs,xs,Nat.zero_add] using all_len test bs each xs 0

def weightRead (ids:n≤2^v) (bank:Bank n k cap) (e:Edge n) :=
  let key:=fun f:Edge n=>fromNat (v+v) (edgeCode ids f).val
  seekKey (key e) (fun r:Record n=>key r.edge) (retained bank)

theorem weight_read_len (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (e:Edge n) :
    (weightRead ids bank e).length=(bankValue ids bank unit e).gates:=by
  unfold weightRead bankValue
  simpa only [Nat.zero_add] using seekKey_len _ _ (retained bank) 0

def sumBits (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) : List (Edge n)→Word u→List Bool
  | [],_=>[]
  | e::es,tot=>
    let w:=fromNat u (bankValue ids bank unit e).result
    weightRead ids bank e++add tot w false++sumBits ids bank unit u es (plus tot w false).result.1

theorem sum_len (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ)
    (es:List (Edge n)) (tot:Word u) (paid:ℕ) :
    paid+(sumBits ids bank unit u es tot).length=(weightsSum (bankValue ids bank unit) u es tot paid).gates:=by
  induction es generalizing paid tot with
  | nil=>simp [sumBits,weightsSum]
  | cons e es ih=>
    simp only [sumBits,weightsSum,List.length_append,weight_read_len ids bank unit,add_len]
    rw [←ih] <;> omega

def valueBits (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (S:Finset (Edge n)) :=
  sumBits ids bank unit u (edgeArray S) (zero u)

@[simp] theorem value_len (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (S:Finset (Edge n)) :
    (valueBits ids bank unit u S).length=(setValue ids bank unit u S).gates := by
  simpa only [valueBits,setValue,Nat.zero_add] using sum_len ids bank unit u (edgeArray S) (zero u) 0

def compareBits (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (best next:Finset (Edge n)) :=
  let a:=(setValue ids bank unit u best).result
  let b:=(setValue ids bank unit u next).result
  validMatching ids next++valueBits ids bank unit u best++valueBits ids bank unit u next++ltBits a b++
    [(gAnd (matchingCheck ids next).result (below a b).result).result]

@[simp] theorem compare_len (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (best next:Finset (Edge n)) :
    (compareBits ids bank unit u best next).length=(compareMatch ids bank unit u best next).gates:=by
  simp [compareBits,compareMatch,gAnd] <;> omega

def subsetBits {m:ℕ} (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (label:Fin m→Edge n)
    (j:ℕ) (small:j≤2^m) (best:Finset (Edge n)) : List Bool :=
  match j with
  | 0=>[]
  | k+1=>
    let candidate:=maskSet label ⟨k,small⟩
    let test:=compareMatch ids bank unit u best candidate
    compareBits ids bank unit u best candidate++subsetBits ids bank unit u label k (by omega) (if test.result then candidate else best)

theorem subset_len {m:ℕ} (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ)
    (label:Fin m→Edge n) (j:ℕ) (small:j≤2^m) (best:Finset (Edge n)) (paid:ℕ) :
    paid+(subsetBits ids bank unit u label j small best).length=(explore ids bank unit u label j small best paid).gates:=by
  induction j generalizing paid best with
  | zero=>simp [subsetBits,explore]
  | succ j ih=>simp only [subsetBits,explore,List.length_append,compare_len];rw [←ih] <;> omega

def localBits (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (S:Finset (Edge n)) :=
  subsetBits ids bank unit u (edgeArray S).get (2^(edgeArray S).length) le_rfl ∅

@[simp] theorem local_len (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (S:Finset (Edge n)) :
    (localBits ids bank unit u S).length=(localSolve ids bank unit u S).gates:=by
  simpa only [localBits,localSolve,Nat.zero_add] using subset_len ids bank unit u (edgeArray S).get _ le_rfl ∅ 0

end MatchingPTAS.Resources.Serial.ProbeWires



-- BEGIN WeightRouterEOFProbeTape
/-! An entire Boolean-output tape for one domain test or one successful
installation. Membership bits, retained original labels, and numerical
cursors are represented separately; a Boolean output occupies one bit. -/
namespace MatchingPTAS.Resources.Serial.ProbeWires
open Finset Improvement
variable {n k cap v : ℕ}

def within (ids:n≤2^v) (s:Vertices n) (e:Edge n) :=
  member ids s e.lo++member ids s e.hi++[(gAnd (readVertex ids s e.lo).result (readVertex ids s e.hi).result).result]

def gather (ids:n≤2^v) (s:Vertices n) (xs:List (Edge n)) :=
  xs.flatMap (within ids s)

theorem gather_len (ids:n≤2^v) (s:Vertices n) (xs acc:List (Edge n)) (paid:ℕ) :
    paid+(gather ids s xs).length=(filterRows ids s xs acc paid).gates := by
  induction xs generalizing paid acc with
  | nil=>simp [gather,filterRows]
  | cons e es ih=>
    simp only [gather,List.flatMap_cons,List.length_append,within,member_len,List.length_singleton,filterRows]
    rw [←ih];simp only [gather,gAnd] <;> omega

def regionInside (ids:n≤2^v) (B:Finset (Edge n)) (s:Finset (Fin n)) :=
  gather ids (vertexRows s) (edgeArray B)

@[simp] theorem region_inside_len (ids:n≤2^v) (B:Finset (Edge n)) (s:Finset (Fin n)) :
    (regionInside ids B s).length=(insideRows ids B s).gates:=by
  simpa only [regionInside,insideRows,Nat.zero_add] using gather_len ids (vertexRows s) (edgeArray B) [] 0

def closureStep (ids:n≤2^v) (s:Vertices n) (e:Edge n) :=
  let x:=(readVertex ids s e.lo).result;let y:=(readVertex ids s e.hi).result
  member ids s e.lo++member ids s e.hi++[(gXor x y).result,(gNot (gXor x y).result).result]

def closureTest (ids:n≤2^v) (s:Vertices n) (e:Edge n) : WithGates Bool :=
  let a:=readVertex ids s e.lo;let b:=readVertex ids s e.hi
  let cross:=gXor a.result b.result;let ok:=gNot cross.result
  ⟨ok.result,a.gates+b.gates+cross.gates+ok.gates⟩

def closedBits (ids:n≤2^v) (M:Finset (Edge n)) (s:Finset (Fin n)) :=
  all (closureTest ids (vertexRows s)) (closureStep ids (vertexRows s)) (edgeArray M)

@[simp] theorem closed_len (ids:n≤2^v) (M:Finset (Edge n)) (s:Finset (Fin n)) :
    (closedBits ids M s).length=(closure ids M s).gates:=by
  have each (e:Edge n):(closureStep ids (vertexRows s) e).length=(closureTest ids (vertexRows s) e).gates:=by
    simp [closureStep,closureTest,gNot,gXor] <;> omega
  change (all (closureTest ids (vertexRows s)) _ _).length=(checkAll (closureTest ids (vertexRows s)) (edgeArray M) 0).gates
  exact (Nat.zero_add _).symm.trans (all_len _ _ each (edgeArray M) 0)

def probe (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (B M:Finset (Edge n)) (s:Finset (Fin n)) :=
  let ins:=(insideRows ids B s).result
  let kept:=(insideRows ids M s).result
  let cand:=(localSolve ids bank unit u ins).result
  let a:=(setValue ids bank unit u kept).result;let b:=(setValue ids bank unit u cand).result
  closedBits ids M s++regionInside ids B s++regionInside ids M s++localBits ids bank unit u ins++
    valueBits ids bank unit u kept++valueBits ids bank unit u cand++ltBits a b++
    [(gAnd (closure ids M s).result (below a b).result).result]

theorem probe_len (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (B M:Finset (Edge n)) (s:Finset (Fin n)) :
    (probe ids bank unit u B M s).length=(regionCheck ids bank unit u B M s).gates:=by
  simp [probe,regionCheck,gAnd] <;> omega

def install (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (B:Finset (Edge n)) (s:Finset (Fin n)) :=
  let ins:=(insideRows ids B s).result
  regionInside ids B s++localBits ids bank unit u ins

theorem install_len (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u:ℕ) (B M:Finset (Edge n)) (s:Finset (Fin n)) :
    (install ids bank unit u B s).length=(gainRows ids bank unit u B M s).gates:=by
  simp [install,gainRows]

theorem flat_tapes (ids:n≤2^v) (bank:Bank n 1 cap) (unit:Record n→ℕ) (u W L:ℕ)
    (B M:Finset (Edge n)) (s:Finset (Fin n)) (size:s.card≤L) (bc:B.card≤cap) (mc:M.card≤cap)
    (weights:∀e,retainedWeight bank unit e≤W) (fit:L^2*W<2^u) :
    let N:=100*(2^(L^2)+1)*(L+1)^5*(cap+1)*(v+u+1)
    (probe ids bank unit u B M s).length≤N ∧ (install ids bank unit u B s).length≤N := by
  intro N
  have monotone:probeGates s.card 1 cap v u L cap≤probeGates L 1 cap v u L cap:=by dsimp [probeGates];gcongr
  have bound:=monotone.trans (flat_probe_bound ..)
  exact ⟨(probe_len ..).le.trans ((bounded_region_probe ids bank unit u W L cap B M s size bc mc weights fit).2.trans bound),
    (install_len ids bank unit u B M s).le.trans ((bounded_region_install ids bank unit u W L cap B M s size bc weights fit).2.trans bound)⟩

end MatchingPTAS.Resources.Serial.ProbeWires



-- BEGIN WeightRouterEOFProbeSpace

/-! Sparse data registers of the Boolean probe. Each row contains an
edge of the original archive; each local mask enumerated by the solver
is a subset of the current induced graph. A region cursor and a subset
cursor are retained, but the list of possible regions is never stored. -/
namespace MatchingPTAS.Resources.Serial.ProbeWires
open Finset Improvement WeightBlocks
variable {n k cap v:ℕ}

private theorem listed_mask {m:ℕ} (label:Fin m→Edge n) (S:Finset (Edge n)) (inS:∀i,label i∈S)
    (c:Fin (2^m)) : maskSet label c⊆S:=by
  intro e mem;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem;exact inS _

theorem explored_support {m:ℕ} (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ)
    (u:ℕ) (S:Finset (Edge n)) (label:Fin m→Edge n) (inS:∀i,label i∈S) (j:ℕ) (room:j≤2^m)
    (best:Finset (Edge n)) (old:best⊆S) (paid:ℕ) :
    (explore ids bank unit u label j room best paid).result⊆S := by
  induction j generalizing best paid with
  | zero=>exact old
  | succ j ih=>
    unfold explore;apply ih
    split
    · exact listed_mask label S inS _
    · exact old

theorem domain_registers (ids:n≤2^v) (bank:Bank n k cap) (unit:Record n→ℕ) (u L:ℕ)
    (B M:Finset (Edge n)) (old:M⊆B) (s:Finset (Fin n)) (size:s.card≤L) :
    let G:=(insideRows ids B s).result
    let H:=(insideRows ids M s).result
    let labels:=edgeArray G
    let candidate:=(localSolve ids bank unit u G).result
    let install:=(gainRows ids bank unit u B M s).result
    G⊆B ∧ H⊆B ∧ H.card≤L^2 ∧ labels.length≤L^2 ∧ candidate⊆G ∧ install⊆B ∧
      (∀c:Fin (2^labels.length),maskSet labels.get c⊆G) ∧
      (∀i,∀room:i≤2^labels.length,∀z⊆G,∀paid,(explore ids bank unit u labels.get i room z paid).result⊆G) := by
  intro G H labels candidate result
  have a:G=inducedEdges B s:=(inside_rows ids B s).1
  have d:H=inducedEdges M s:=(inside_rows ids M s).1
  have gs:G⊆B:=a ▸ filter_subset ..
  have hs:H⊆M:=d ▸ filter_subset ..
  have small (E:Finset (Edge n)):(inducedEdges E s).card≤L^2:=(induced_card _ _).trans (Nat.pow_le_pow_left size _)
  have inG (i:Fin labels.length):labels.get i∈G:=mem_edgeArray.mp (List.get_mem labels i)
  have c:candidate⊆G:=explored_support ids bank unit u G labels.get inG _ le_rfl ∅ (empty_subset _) 0
  refine ⟨gs,hs.trans old,d ▸ small M,?_,c,union_subset ((filter_subset ..).trans old) (c.trans gs),listed_mask labels.get G inG,?_⟩
  · change (edgeArray G).length≤_;rw [length_edgeArray,a];exact small B
  · intro i ri z rz paid;exact explored_support ids bank unit u G labels.get inG i ri z rz paid

def paddedTape (xs:List Bool) (capacity:ℕ) (room:xs.length≤capacity) : Vector Bool capacity :=
  ⟨(xs++List.replicate (capacity-xs.length) false).toArray,by simp;omega⟩

theorem tape_reload (xs:List Bool) (capacity:ℕ) (room:xs.length≤capacity) :
    (paddedTape xs capacity room).toList.take xs.length=xs:=by simp [paddedTape]

def edgeMasks {n:ℕ} (xs:List (Edge n)) (number:ℕ) := (poolCodec xs).vec number

def tapeMemory (L m v u:ℕ) := 100*(2^(L^2)+1)*(L+1)^5*(m+1)*(v+u+1)
def localMemory (n B L m v u:ℕ) :=
  -- Original records, canonical edge table, and a sequential filter view.
  3*((v+v+B+B+1)*m)+12*m+
  -- Local best/candidate and induced arrays, complete local subset cursor.
  4*((v+v+1)*(L^2))+((v+1)*L+1)+(L^2+1)+
  -- Vertex predicate, accumulator, comparison operands, and original-ID words.
  2*n+12*(v+v+u+B+1)+tapeMemory L m v u

theorem flat_probe_storage (ids:n≤2^v) (bank:Bank n 1 cap) (unit:Record n→ℕ) (u W L B:ℕ)
    (E M:Finset (Edge n)) (s:Finset (Fin n)) (size:s.card≤L) (ec:E.card≤cap) (old:M⊆E)
    (weights:∀e,retainedWeight bank unit e≤W) (fit:L^2*W<2^u) :
    let items:=edgeArray (insideRows ids E s).result
    let probes:=probe ids bank unit u E M s
    let updates:=install ids bank unit u E s
    (max probes.length updates.length≤tapeMemory L cap v u) ∧
    items.length≤L^2 ∧ (∀j:Fin (2^items.length),maskSet items.get j⊆E) ∧
    3*((v+v+B+B+1)*cap)+12*cap+4*((v+v+1)*(L^2))+((v+1)*L+1)+(L^2+1)+
      2*n+12*(v+v+u+B+1)+max probes.length updates.length≤localMemory n B L cap v u := by
  intro items probes updates
  have t:=flat_tapes ids bank unit u W L E M s size ec ((card_le_card old).trans ec) weights fit
  have peak:=max_le t.1 t.2
  obtain ⟨gs,_,_,count,_,_,mask,_⟩:=domain_registers ids bank unit u L E M old s size
  exact ⟨peak,count,fun j=>(mask j).trans gs,Nat.add_le_add_left peak _⟩

theorem wire_registers (ids:n≤2^v) (bank:Bank n 1 cap) (unit:Record n→ℕ) (u W L:ℕ)
    (E M:Finset (Edge n)) (s:Finset (Fin n)) (size:s.card≤L) (ec:E.card≤cap) (old:M⊆E)
    (weights:∀e,retainedWeight bank unit e≤W) (fit:L^2*W<2^u) :
    let N:=tapeMemory L cap v u
    let z:=probe ids bank unit u E M s
    let y:=install ids bank unit u E s
    Nonempty (Vector Bool N ↪ Fin (2^N)) ∧
      ∃a b:Vector Bool N,a.toList.take z.length=z ∧ b.toList.take y.length=y := by
  intro N z y
  obtain ⟨zx,yx⟩:=flat_tapes ids bank unit u W L E M s size ec ((card_le_card old).trans ec) weights fit
  have codec:Codec (Vector Bool N) N:=by simpa only [Nat.one_mul] using boolCodec.vec N
  exact ⟨⟨⟨codec.put,codec.inj⟩⟩,paddedTape z N zx,paddedTape y N yx,tape_reload z N zx,tape_reload y N yx⟩

set_option maxRecDepth 16000 in
theorem local_memory_bound (n B L m v u:ℕ) :
    localMemory n B L m v u ≤
      1000*(2^(L^2)+1)*(L+1)^5*(n+m+1)*(B+v+u+1) := by
  simp only [localMemory,tapeMemory]
  generalize 2^(L^2)=z
  ring_nf
  omega

end MatchingPTAS.Resources.Serial.ProbeWires



-- BEGIN WeightRouterEOFInstall
/-! Rewriting the incumbent at an installation is an actual pass over
the original row positions. This accounts for forming the filtered
incumbent and unioning the chosen local edges. -/
namespace MatchingPTAS.Resources.Serial.ProbeWires
open Finset Improvement WeightBlocks
variable {n v:ℕ}

def edgeKey (ids:n≤2^v) (e:Edge n) := fromNat (v+v) (edgeCode ids e).val

def installedBit (ids:n≤2^v) (s:Vertices n) (localEdges:List (Edge n)) (e:Edge n) (old:Bool) :=
  let inside:=readVertex ids s e.lo
  let outside:=gNot inside.result
  let keep:=gAnd old outside.result
  let chosen:=find (edgeKey ids e) (edgeKey ids) localEdges 0
  let yes:=gOr keep.result chosen.result.isSome
  (⟨yes.result,inside.gates+outside.gates+keep.gates+chosen.gates+yes.gates⟩:WithGates Bool)

def installedWires (ids:n≤2^v) (s:Vertices n) (ls:List (Edge n)) (e:Edge n) (old:Bool) :=
  let hit:=(readVertex ids s e.lo).result
  let got:=(find (edgeKey ids e) (edgeKey ids) ls 0).result.isSome
  member ids s e.lo++[!hit,old && !hit]++seekKey (edgeKey ids e) (edgeKey ids) ls++[(old && !hit)||got]

theorem installed_bit (ids:n≤2^v) (s:Vertices n) (es:List (Edge n)) (e:Edge n) (old:Bool) :
    let z:=installedBit ids s es e old
    z.result=((old && decide (e.lo∉s.rows)) || decide (e∈es)) ∧
      (installedWires ids s es e old).length=z.gates ∧
      z.gates≤s.rows.length*(3*v)+es.length*(6*v)+3 := by
  intro z
  have key (f:Edge n) : val (edgeKey ids f)=(edgeCode ids f).val:=fromNat_val _ _ (edgeCode ids f).isLt
  obtain ⟨lookup,cost⟩:=find_spec (edgeKey ids e) (edgeKey ids) es 0
  have eq (a b:Edge n):val (edgeKey ids a)=val (edgeKey ids b) ↔ a=b:=by rw [key,key];exact ⟨fun h=>edgeCode_inj ids (Fin.ext h),fun h=>h ▸ rfl⟩
  have got : (find (edgeKey ids e) (edgeKey ids) es 0).result.isSome=decide (e∈es):=by
    rw [lookup];apply Bool.eq_iff_iff.mpr
    simp [List.find?_isSome,eq]
  have vert : (readVertex ids s e.lo).result=decide (e.lo∈s.rows):=by apply Bool.eq_iff_iff.mpr;simpa using (read_vertex ids s e.lo).1
  have price : (readVertex ids s e.lo).gates≤s.rows.length*(3*v):=by dsimp [readVertex];simpa only [Nat.zero_add] using (find_spec (vertexKey ids e.lo) (vertexKey ids) s.rows 0).2
  have len:=seekKey_len (edgeKey ids e) (edgeKey ids) es 0
  constructor
  · simp [installedBit,gOr,gAnd,gNot,got,vert,z]
  · constructor
    · simp only [installedWires,List.length_append,List.length_cons,List.length_nil,member_len,installedBit,gAnd,gNot,gOr,z]
      omega
    · change (readVertex ids s e.lo).gates+1+1+(find _ _ es 0).gates+1≤_
      nlinarith only [price,cost]

def installPass (ids:n≤2^v) (rows:List (Edge n)) (M:Finset (Edge n)) (s:Finset (Fin n)) (ls:List (Edge n)) :=
  rows.map (fun e=>installedBit ids (vertexRows s) ls e (decide (e∈M)))

theorem install_pass (ids:n≤2^v) (rows:List (Edge n)) (M:Finset (Edge n)) (s:Finset (Fin n))
    (ls:List (Edge n)) (L:ℕ) (region:s.card≤L) (small:ls.length≤L^2) :
    let rs:=installPass ids rows M s ls
    rs.map WithGates.result=rows.map (fun e=>decide (e∈M.filter (fun d=>d.lo∉s)∪ls.toFinset)) ∧
    (rs.map WithGates.gates).sum≤rows.length*(L*(3*v)+L^2*(6*v)+3) := by
  intro rs
  constructor
  · simp only [rs,installPass,List.map_map];apply List.map_congr_left
    intro e _
    have one:=(installed_bit ids (vertexRows s) ls e (decide (e∈M))).1
    simpa [vertexRows,Function.comp_def] using one
  · have each (z)(hz:z∈rs):z.gates≤L*(3*v)+L^2*(6*v)+3:=by
      obtain ⟨e,_,rfl⟩:=List.mem_map.mp hz
      apply (installed_bit ids (vertexRows s) ls e (decide (e∈M))).2.2.trans
      simp only [vertexRows,Finset.length_sort];gcongr
    have bound:=List.sum_le_card_nsmul (rs.map WithGates.gates) (L*(3*v)+L^2*(6*v)+3) (by
      intro x hx;obtain ⟨z,h,rfl⟩:=List.mem_map.mp hx;exact each z h)
    simpa [rs,installPass] using bound

end MatchingPTAS.Resources.Serial.ProbeWires
