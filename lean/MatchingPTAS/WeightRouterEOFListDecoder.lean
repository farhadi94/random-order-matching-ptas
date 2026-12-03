import MatchingPTAS.WeightRouterEOFDigits
import MatchingPTAS.WeightRouterEOFNavigation
import MatchingPTAS.WeightRouterEOFLabelCost
import Mathlib.Data.Finset.Sort
import MatchingPTAS.WeightRouterEOFTrackedLabels

/- WeightRouterEOFListSearch -/

/-! A subset search over the actual sorted array of induced edges.
The candidate comes from the binary cursor. The current best list is
passed to the next comparison without reconstructing it from a set. -/
namespace MatchingPTAS.Resources.Serial
open Improvement Finset WeightBlocks
variable {n m v:ℕ}

def arrayValue (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ) (es:List (Edge n)) :=
  weightsSum (bankValue ids bank unit) u es (zero u) 0

def arrayCompare (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ)
    (best next:List (Edge n)) :WithGates Bool :=
  let good:=checkAll (fun e=>checkAll (edgeCompatible ids e) next 0) next 0
  let p:=arrayValue ids bank unit u best
  let q:=arrayValue ids bank unit u next
  let inc:=below p.result q.result
  let yes:=gAnd good.result inc.result
  ⟨yes.result,good.gates+p.gates+q.gates+inc.gates+yes.gates⟩

theorem array_compare (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ) (S T:Finset (Edge n)) :
    arrayCompare ids bank unit u (edgeArray S) (edgeArray T)=compareMatch ids bank unit u S T:=rfl

def arrayExplore (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ) (es:List (Edge n))
    (j:ℕ) (safe:j≤2^es.length) (best:List (Edge n)) (paid:ℕ) :WithGates (List (Edge n)) :=
  match j with
  | 0=>⟨best,paid⟩
  | t+1=>
    let candidate:=addressMask es ⟨t,safe⟩
    let take:=arrayCompare ids bank unit u best candidate.result
    arrayExplore ids bank unit u es t (by omega) (if take.result then candidate.result else best)
      (paid+candidate.gates+take.gates)

def cursorWork (s:ℕ) :=s*((s+2)*(6*(s+3)))+s*(3*(s+2))

theorem array_explore (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ) (S:Finset (Edge n))
    (j:ℕ) (safe:j≤2^(edgeArray S).length) (best:Finset (Edge n)) (paid:ℕ) :
    let es:=edgeArray S
    let q:=arrayExplore ids bank unit u es j safe (edgeArray best) paid
    let h:=explore ids bank unit u es.get j safe best 0
    q.result=edgeArray h.result ∧ q.gates=paid+j*cursorWork es.length+h.gates := by
  intro es
  have ref (i)(hi:i≤2^es.length) (best:Finset (Edge n)) (a b:ℕ) :
      let q:=arrayExplore ids bank unit u es i hi (edgeArray best) a
      let h:=explore ids bank unit u es.get i hi best b
      q.result=edgeArray h.result ∧ q.gates+b=a+i*cursorWork es.length+h.gates := by
    induction i generalizing best a b with
    | zero=>simp [arrayExplore,explore]
    | succ i ih=>
      let z:Fin (2^es.length):=⟨i,hi⟩
      let t:=maskSet es.get z
      let comp:=compareMatch ids bank unit u best t
      have addr:=address_mask S z
      have same:(addressMask es z).result=edgeArray t:=addr.1
      have gate:(addressMask es z).gates=cursorWork es.length:=by
        change _=es.length*((es.length+2)*(6*(es.length+3)))+es.length*(3*(es.length+2))
        simpa only [Nat.add_assoc] using addr.2
      simp only [arrayExplore,explore,show (addressMask es ⟨i,hi⟩).result=edgeArray t from same,array_compare,
        show (addressMask es ⟨i,hi⟩).gates=cursorWork es.length from gate]
      change (arrayExplore ids bank unit u es i _ (if comp.result then edgeArray t else edgeArray best) _).result=
        edgeArray (explore ids bank unit u es.get i _ (if comp.result then t else best) _).result ∧ _
      cases hit:comp.result with
      |false=>
        have sub:=ih (by omega) best (a+cursorWork es.length+comp.gates) (b+comp.gates)
        simp only [Bool.false_eq_true,↓reduceIte] at *
        refine ⟨sub.1,?_⟩
        have cash:=sub.2
        dsimp only [comp,t,z,es] at cash ⊢
        simp only [Nat.succ_mul,cursorWork,Nat.add_assoc] at cash ⊢
        omega
      |true=>
        have sub:=ih (by omega) t (a+cursorWork es.length+comp.gates) (b+comp.gates)
        simp only [↓reduceIte] at *
        refine ⟨sub.1,?_⟩
        have cash:=sub.2
        dsimp only [comp,t,z,es] at cash ⊢
        simp only [Nat.succ_mul,cursorWork,Nat.add_assoc] at cash ⊢
        omega
  simpa only [Nat.add_zero] using ref j safe best paid 0

def arrayOpt (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ) (es:List (Edge n)) :=
  arrayExplore ids bank unit u es (2^es.length) le_rfl [] 0

theorem array_opt (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ) (S:Finset (Edge n)) :
    let h:=arrayOpt ids bank unit u (edgeArray S)
    let g:=localSolve ids bank unit u S
    h.result=edgeArray g.result ∧
    h.gates=2^(edgeArray S).length*cursorWork (edgeArray S).length+g.gates := by
  have t:=array_explore ids bank unit u S (2^(edgeArray S).length) le_rfl ∅ 0
  have empty:edgeArray (∅:Finset (Edge n))=[]:=by simp [edgeArray]
  simpa only [arrayOpt,empty,Nat.zero_add,localSolve] using t

end MatchingPTAS.Resources.Serial

/- WeightRouterEOFVertexArray -/

/-! Recover the sorted region list by scanning vertex identifiers in
ascending order against the actual decoded coordinate digits. This
preserves each subsequent short-circuit comparison's input order. -/
namespace MatchingPTAS.Resources.Serial
open Finset WeightBlocks UnknownLength
variable {n v:ℕ}

def vertexAddressWork (n v L:ℕ) :=addressWork v L+n*(L*(3*v))

def addressSafe (ids:n≤2^v) (L:ℕ) : n+1<2^navigationWidth v L := by
  have hi:n+1≤2^(v+1):=by rw [pow_succ];have:=Nat.two_pow_pos v;omega
  have lt:v+1<navigationWidth v L:=by dsimp [navigationWidth];rw [Nat.mul_succ];omega
  exact hi.trans_lt (Nat.pow_lt_pow_right (by decide) lt)

def unsortedVertices (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) :=
  let w:=navigationWidth v L
  let ds:=radix (fromNat w (n+1)) L (fromNat w z.val)
  let digit:=fun i=>vertexDigit n ((Nat.lt_succ_self _).trans (addressSafe ids L)) (ds.result i)
  (⟨(List.finRange L).filterMap (fun i=>(digit i).result),ds.gates+∑i,(digit i).gates⟩:WithGates (List (Fin n)))

def scanVertex (ids:n≤2^v) (raw:List (Fin n)) (z:Fin n) :=
  let hit:=find (vertexKey ids z) (vertexKey ids) raw 0
  (⟨hit.result.isSome,hit.gates⟩:WithGates Bool)

theorem scan_vertex (ids:n≤2^v) (raw:List (Fin n)) (z:Fin n) :
    (scanVertex ids raw z).result=decide (z∈raw) ∧ (scanVertex ids raw z).gates≤raw.length*(3*v):=by
  obtain ⟨eq,c⟩:=find_spec (vertexKey ids z) (vertexKey ids) raw 0
  have cast (x:Fin n):val (vertexKey ids x)=x.val:=fromNat_val _ _ (x.isLt.trans_le ids)
  simp_rw [cast] at eq
  constructor
  · change (find _ _ _ _).result.isSome=_
    rw [eq];apply Bool.eq_iff_iff.mpr
    simp only [List.find?_isSome,List.any_eq_true,Bool.decide_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi,same⟩;exact (Fin.ext same : i=z) ▸ hi
    · intro h;exact ⟨z,h,rfl⟩
  · simpa only [scanVertex,Nat.zero_add] using c

def vertexArray (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) :=
  let raw:=unsortedVertices ids L z
  let table:=gateFilter (scanVertex ids raw.result) (List.finRange n)
  (⟨table.result,raw.gates+table.gates⟩:WithGates (List (Fin n)))

theorem vertex_array (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) :
    let a:=vertexArray ids L z
    a.result=(vertexRows (region n L z)).rows ∧ a.gates≤vertexAddressWork n v L := by
  let raw:=unsortedVertices ids L z
  have wsz:(n+1)^L≤2^navigationWidth v L:=by
    have base:n+1≤2^(v+1):=by rw [pow_succ];have:=Nat.two_pow_pos v;omega
    have pow:(n+1)^L≤2^((v+1)*L):=by rw [pow_mul];exact Nat.pow_le_pow_left base _
    apply pow.trans (Nat.pow_le_pow_right (by decide) _)
    dsimp [navigationWidth];rw [Nat.mul_succ];omega
  have geom:=region_bits (addressSafe ids L) z (z.isLt.trans_le wsz)
  have set:raw.result.toFinset=region n L z:=geom.1
  have price:raw.gates=addressWork v L:=geom.2
  have limit:raw.result.length≤L:=(List.length_filterMap_le ..).trans_eq List.length_finRange
  let test:=scanVertex ids raw.result
  have choose:=gate_filter test (List.finRange n) (L*(3*v)) (fun e _=>(scan_vertex ids _ e).2.trans (Nat.mul_le_mul_right _ limit))
  let ls:=(List.finRange n).filter (fun x=>decide (x∈raw.result))
  have pick:(gateFilter test (List.finRange n)).result=ls:=choose.1.trans (List.filter_congr (fun x _=>(scan_vertex ids _ x).1))
  have mem:ls.toFinset=region n L z:=by rw [←set];ext i;simp [ls]
  have order:ls.Pairwise (·≤·):=by
    dsimp [ls];apply List.Pairwise.filter
    rw [←Fin.sort_univ];exact Finset.pairwise_sort _ _
  have once:ls.Nodup:=(List.nodup_finRange n).filter _
  have repr:ls=(vertexRows (region n L z)).rows:=by
    change ls=(region n L z).sort (·≤·)
    rw [←mem];exact ((List.toFinset_sort (·≤·) once).mpr order).symm
  constructor
  · exact pick.trans repr
  · change raw.gates+(gateFilter test (List.finRange n)).gates≤_
    rw [price];apply Nat.add_le_add_left
    simpa only [List.length_finRange] using choose.2

end MatchingPTAS.Resources.Serial

/- WeightRouterEOFListProbe -/

namespace MatchingPTAS.Resources.Serial
open Improvement Finset WeightBlocks ProbeWires
variable {n m v:ℕ}

def vertexTable (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) :WithGates (Vertices n) :=
  let q:=vertexArray ids L z
  ⟨⟨q.result,(vertex_array ids L z).1 ▸ (vertexRows (region n L z)).simple⟩,q.gates⟩

theorem vertex_table (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) :
    (vertexTable ids L z).result=vertexRows (region n L z) ∧ (vertexTable ids L z).gates≤vertexAddressWork n v L:=by
  refine ⟨?_,(vertex_array ..).2⟩
  have ext (s t:Vertices n)(h:s.rows=t.rows):s=t:=by cases s;cases t;cases h;rfl
  exact ext _ _ (vertex_array ..).1

def arrayClosure (ids:n≤2^v) (vs:Vertices n) (old:List (Edge n)) :=
  checkAll (fun e:Edge n=>
    let x:=readVertex ids vs e.lo
    let y:=readVertex ids vs e.hi
    let cross:=gXor x.result y.result
    let same:=gNot cross.result
    ⟨same.result,x.gates+y.gates+cross.gates+same.gates⟩) old 0

theorem array_inside (ids:n≤2^v) (E:Finset (Edge n)) (s:Finset (Fin n)) :
    let a:=filterRows ids (vertexRows s) (edgeArray E) [] 0
    a.result=edgeArray (insideRows ids E s).result ∧ a.gates=(insideRows ids E s).gates := by
  refine ⟨?_,rfl⟩
  rw [(filter_rows ..).1,(inside_rows ids E s).1]
  simp only [List.reverse_nil,List.nil_append,vertexRows_set]
  exact ordered_view E _

def arrayProbe (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ)
    (es old:List (Edge n)) (vs:Vertices n) :WithGates Bool :=
  let closure:=arrayClosure ids vs old
  let small:=filterRows ids vs es [] 0
  let before:=filterRows ids vs old [] 0
  let best:=arrayOpt ids bank unit u small.result
  let prev:=arrayValue ids bank unit u before.result
  let next:=arrayValue ids bank unit u best.result
  let more:=below prev.result next.result
  let yes:=gAnd closure.result more.result
  ⟨yes.result,closure.gates+small.gates+before.gates+best.gates+prev.gates+next.gates+more.gates+yes.gates⟩

def localCursorWork (L:ℕ) :=2^(L^2)*cursorWork (L^2)

theorem cursor_work_mono {l L:ℕ} (lh:l≤L) :
    2^l*cursorWork l≤2^L*cursorWork L:=by dsimp [cursorWork];gcongr <;> decide

theorem array_probe (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u W L:ℕ)
    (E M:Finset (Edge n)) (s:Finset (Fin n)) (sub:M⊆E) (ec:E.card≤m) (rc:s.card≤L)
    (weights:∀e,retainedWeight bank unit e≤W) (room:L^2*W<2^u) :
    let y:=arrayProbe ids bank unit u (edgeArray E) (edgeArray M) (vertexRows s)
    y.result=(regionCheck ids bank unit u E M s).result ∧ y.gates≤tapeMemory L m v u+localCursorWork L := by
  intro y
  let a:=insideRows ids E s
  let o:=localSolve ids bank unit u a.result
  let before:=insideRows ids M s
  obtain ⟨ain,ag⟩:=array_inside ids E s
  obtain ⟨bin,bg⟩:=array_inside ids M s
  have op:=array_opt ids bank unit u a.result
  have close:arrayClosure ids (vertexRows s) (edgeArray M)=closure ids M s:=rfl
  let ambient:=regionCheck ids bank unit u E M s
  have trueCost : y.result=ambient.result ∧
      y.gates=ambient.gates+2^(edgeArray a.result).length*cursorWork (edgeArray a.result).length:=by
    dsimp only [y,ambient,arrayProbe,regionCheck]
    rw [ain,bin,ag,bg,close]
    change _ ∧ _
    simp only [show (arrayOpt ids bank unit u (edgeArray (insideRows ids E s).result)).result=edgeArray o.result from op.1,
      show (arrayOpt ids bank unit u (edgeArray (insideRows ids E s).result)).gates=_ from op.2]
    constructor
    · rfl
    · change _ + _ + _ + (_ + _) + _ + _ + _ + _=_+_
      dsimp only [o,a,before,arrayValue,setValue] at *
      omega
  have cheap:ambient.gates≤tapeMemory L m v u:=by
    have g:=(flat_tapes ids bank unit u W L E M s rc ec ((card_le_card sub).trans ec) weights room).1
    rwa [probe_len] at g
  have small:(edgeArray a.result).length≤L^2:=by
    rw [length_edgeArray,show a.result=inducedEdges E s from (inside_rows ids E s).1]
    exact (induced_card ..).trans (Nat.pow_le_pow_left rc 2)
  exact ⟨trueCost.1,trueCost.2 ▸ Nat.add_le_add cheap (cursor_work_mono small)⟩

end MatchingPTAS.Resources.Serial

/- WeightRouterEOFListInstall -/

namespace MatchingPTAS.Resources.Serial
open Improvement Finset WeightBlocks ProbeWires UnknownLength
variable {n m v:ℕ}

def inArray (ids:n≤2^v) (es:List (Edge n)) (e:Edge n) :WithGates Bool :=
  let hit:=find (edgeKey ids e) (edgeKey ids) es 0
  ⟨hit.result.isSome,hit.gates⟩

theorem in_array (ids:n≤2^v) (es:List (Edge n)) (e:Edge n) :
    (inArray ids es e).result=decide (e∈es) ∧ (inArray ids es e).gates≤es.length*(6*v):=by
  have bits (e:Edge n):val (edgeKey ids e)=(edgeCode ids e).val:=fromNat_val _ _ (edgeCode ids e).isLt
  have eq (a b:Edge n):val (edgeKey ids a)=val (edgeKey ids b) ↔ a=b:=by
    rw [bits,bits];exact ⟨fun h=>edgeCode_inj ids (Fin.ext h),fun h=>h ▸ rfl⟩
  obtain ⟨hit,c⟩:=find_spec (edgeKey ids e) (edgeKey ids) es 0
  constructor
  · change (find _ _ _ _).result.isSome=_
    rw [hit];apply Bool.eq_iff_iff.mpr;simp [eq,List.find?_isSome]
  · change (find _ _ _ _).gates≤_;apply c.trans;rw [Nat.zero_add];apply le_of_eq;ring

def maskRow (ids:n≤2^v) (vs:Vertices n) (old localRows:List (Edge n)) (e:Edge n) :=
  let prior:=inArray ids old e
  let next:=installedBit ids vs localRows e prior.result
  (⟨next.result,prior.gates+next.gates⟩:WithGates Bool)

def arrayInstall (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ)
    (es old:List (Edge n)) (vs:Vertices n) :WithGates (List (Edge n)) :=
  let inside:=filterRows ids vs es [] 0
  let opt:=arrayOpt ids bank unit u inside.result
  let f:=gateFilter (maskRow ids vs old opt.result) es
  ⟨f.result,inside.gates+opt.gates+f.gates⟩

def installWork (m v u L:ℕ) :=tapeMemory L m v u+localCursorWork L+
  m*(m*(6*v)+L*(3*v)+L^2*(6*v)+3)

theorem array_install (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u W L:ℕ)
    (E M:Finset (Edge n)) (s:Finset (Fin n)) (sub:M⊆E) (ec:E.card≤m) (rc:s.card≤L)
    (weights:∀e,retainedWeight bank unit e≤W) (room:L^2*W<2^u) :
    let y:=arrayInstall ids bank unit u (edgeArray E) (edgeArray M) (vertexRows s)
    y.result=edgeArray (gainRows ids bank unit u E M s).result ∧ y.gates≤ installWork m v u L := by
  let a:=insideRows ids E s
  let best:=localSolve ids bank unit u a.result
  let result:=M.filter (fun e=>e.lo∉s)∪best.result
  have ain:=array_inside ids E s
  have localIn:=(inside_rows ids E s).1
  have small:(edgeArray a.result).length≤L^2:=by rw [length_edgeArray,localIn];exact (induced_card ..).trans (Nat.pow_le_pow_left rc 2)
  obtain ⟨safe,_,_,_,chosen,_,_,_⟩:=domain_registers ids bank unit u L E M sub s rc
  have sm:(edgeArray best.result).length≤L^2:=by simp only [length_edgeArray] at small ⊢;exact (card_le_card chosen).trans small
  have covered:result⊆E:=union_subset ((filter_subset ..).trans sub) (chosen.trans safe)
  let test:=maskRow ids (vertexRows s) (edgeArray M) (edgeArray best.result)
  let cost:=m*(6*v)+L*(3*v)+L^2*(6*v)+3
  have bit (e:Edge n): (test e).result=decide (e∈result) ∧ (test e).gates≤cost:=by
    have old:=in_array ids (edgeArray M) e
    have next:=installed_bit ids (vertexRows s) (edgeArray best.result) e (inArray ids (edgeArray M) e).result
    have prev: (edgeArray M).length≤m:=by rw [length_edgeArray];exact (card_le_card sub).trans ec
    have co: (inArray ids (edgeArray M) e).gates≤m*(6*v):=old.2.trans (Nat.mul_le_mul_right _ prev)
    constructor
    · change (installedBit ..).result=_
      rw [next.1,old.1]
      apply Bool.eq_iff_iff.mpr;simp [result,vertexRows]
    · change (inArray ..).gates+(installedBit ..).gates≤_
      have nxt:=(next.2.2.trans (by
        change _≤L*(3*v)+L^2*(6*v)+3
        simp only [vertexRows,length_sort];gcongr))
      dsimp [cost];omega
  have gate:=gate_filter test (edgeArray E) cost (fun e _=>(bit e).2)
  have rows:(gateFilter test (edgeArray E)).result=edgeArray result:=by
    rw [gate.1,(List.filter_congr (fun e _=>(bit e).1)),ordered_view]
    exact congrArg edgeArray (by ext e;exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨covered h,h⟩⟩)
  have opt:=array_opt ids bank unit u a.result
  have base: a.gates+best.gates≤tapeMemory L m v u:=by
    have g:=(flat_tapes ids bank unit u W L E M s rc ec ((card_le_card sub).trans ec) weights room).2
    rwa [install_len (M:=M)] at g
  have extra:=cursor_work_mono small
  have all:(gateFilter test (edgeArray E)).gates≤m*cost:=gate.2.trans (by rw [length_edgeArray];gcongr)
  dsimp only [arrayInstall]
  rw [ain.1,ain.2,show (arrayOpt ids bank unit u (edgeArray (insideRows ids E s).result)).result=edgeArray best.result from opt.1,
      show (arrayOpt ids bank unit u (edgeArray (insideRows ids E s).result)).gates=_ from opt.2]
  refine ⟨rows,?_⟩
  change a.gates+(_+best.gates)+(gateFilter test (edgeArray E)).gates≤_
  change _≤tapeMemory L m v u+localCursorWork L+m*cost
  dsimp only [localCursorWork] at *
  omega

end MatchingPTAS.Resources.Serial

/- WeightRouterEOFListLoop -/

namespace MatchingPTAS.Resources.Serial
open Improvement Finset WeightBlocks ProbeWires
variable {n m v:ℕ}

def arrayTest (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u L:ℕ)
    (es old:List (Edge n)) (z:Fin ((n+1)^L)) :WithGates Bool :=
  let s:=vertexTable ids L z
  let test:=arrayProbe ids bank unit u es old s.result
  ⟨test.result,s.gates+test.gates⟩

def arrayFind (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u L:ℕ)
    (es old:List (Edge n)) :=
  firstHit (arrayTest ids bank unit u L es old) ((n+1)^L) le_rfl 0

def arrayFindWork (n m v u L:ℕ) :=(n+1)^L*(vertexAddressWork n v L+tapeMemory L m v u+localCursorWork L)

theorem array_find (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u W L:ℕ)
    (E M:Finset (Edge n)) (sub:M⊆E) (ec:E.card≤m) (weights:∀e,retainedWeight bank unit e≤W) (room:L^2*W<2^u) :
    let f:=arrayFind ids bank unit u L (edgeArray E) (edgeArray M)
    f.result.map (region n L)=fastFind E M (retainedWeight bank unit) L ∧ f.gates≤arrayFindWork n m v u L:=by
  intro f
  let test:=arrayTest ids bank unit u L (edgeArray E) (edgeArray M)
  let price:=vertexAddressWork n v L+tapeMemory L m v u+localCursorWork L
  have each (z:Fin ((n+1)^L)): (test z).result=checkRegion E M (retainedWeight bank unit) (region n L z) ∧ (test z).gates≤price:=by
    obtain ⟨sv,sg⟩:=vertex_table ids L z
    have probe:=array_probe ids bank unit u W L E M (region n L z) sub ec (region_le ..) weights room
    have actual:=(region_check ids bank unit u W L m E M (region n L z) (region_le ..) ec ((card_le_card sub).trans ec) weights room).1
    dsimp only [test,arrayTest];rw [sv]
    exact ⟨probe.1.trans actual,(Nat.add_le_add sg probe.2).trans_eq (Nat.add_assoc ..).symm⟩
  have hit:=first_hit test price (fun z=>(each z).2) ((n+1)^L) le_rfl 0
  have eq:(fun z=>(test z).result)=fun z=>checkRegion E M (retainedWeight bank unit) (region n L z):=funext fun z=>(each z).1
  rw [eq] at hit
  rw [Nat.zero_add] at hit
  exact ⟨congrArg (Option.map (region n L)) hit.1,hit.2⟩

def arrayLoop (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u L:ℕ) (es:List (Edge n)) :
    ℕ→List (Edge n)→ℕ→WithGates (List (Edge n))
  | 0,old,paid=>⟨old,paid⟩
  | fuel+1,old,paid=>
    let hit:=arrayFind ids bank unit u L es old
    match hit.result with
    | none=>⟨old,paid+hit.gates⟩
    | some z=>
      let vs:=vertexTable ids L z
      let next:=arrayInstall ids bank unit u es old vs.result
      arrayLoop ids bank unit u L es fuel next.result (paid+hit.gates+vs.gates+next.gates)

def arrayIteration (n m v u L:ℕ) :=arrayFindWork n m v u L+vertexAddressWork n v L+installWork m v u L

theorem array_loop (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u W L:ℕ)
    (E M:Finset (Edge n)) (sub:M⊆E) (ec:E.card≤m) (weights:∀e,retainedWeight bank unit e≤W)
    (room:L^2*W<2^u) (fuel spent:ℕ) :
    let q:=arrayLoop ids bank unit u L (edgeArray E) fuel (edgeArray M) spent
    q.result=edgeArray (fastDecode E (retainedWeight bank unit) L fuel M) ∧ q.gates≤spent+fuel*arrayIteration n m v u L:=by
  induction fuel generalizing M spent with
  |zero=>simp [arrayLoop,fastDecode]
  |succ i ih=>
    let f:=arrayFind ids bank unit u L (edgeArray E) (edgeArray M)
    have ⟨find,work⟩:=array_find ids bank unit u W L E M sub ec weights room
    change f.result.map _=_ at find
    cases hit:f.result with
    |none=>
      have no:fastFind E M (retainedWeight bank unit) L=none:=find.symm.trans (congrArg _ hit)
      simp only [arrayLoop,show (arrayFind ids bank unit u L (edgeArray E) (edgeArray M)).result=none from hit,fastDecode,no,true_and]
      apply Nat.add_le_add_left
      exact (work.trans (by dsimp [arrayIteration];omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))
    |some z=>
      let s:=region n L z
      let next:=fastInstall E M (retainedWeight bank unit) s
      have yes:fastFind E M (retainedWeight bank unit) L=some s:=find.symm.trans (congrArg _ hit)
      obtain ⟨vr,vc⟩:=vertex_table ids L z
      have inst:=array_install ids bank unit u W L E M s sub ec (region_le ..) weights room
      have gain: (gainRows ids bank unit u E M s).result=next:=(gain_rows ids bank unit u W L m E M s (region_le ..) ec weights room).1
      have nextSub:next⊆E:=by
        have rows:=domain_registers ids bank unit u L E M sub s (region_le ..)
        exact gain ▸ union_subset ((filter_subset ..).trans sub) (rows.2.2.2.2.1.trans rows.1)
      let out:=arrayInstall ids bank unit u (edgeArray E) (edgeArray M) (vertexRows s)
      have install:out.result=edgeArray next:=inst.1.trans (congrArg edgeArray gain)
      let cost:=spent+f.gates+(vertexTable ids L z).gates+out.gates
      have smaller:=ih next nextSub cost
      simp only [arrayLoop,show (arrayFind ids bank unit u L (edgeArray E) (edgeArray M)).result=some z from hit,
        vr,show (arrayInstall ids bank unit u (edgeArray E) (edgeArray M) (vertexRows (region n L z))).result=edgeArray next from install,
        fastDecode,yes]
      refine ⟨smaller.1,smaller.2.trans ?_⟩
      have one:f.gates+(vertexTable ids L z).gates+out.gates≤arrayIteration n m v u L:=Nat.add_le_add (Nat.add_le_add work vc) inst.2
      rw [Nat.succ_mul];dsimp only [cost];omega

end MatchingPTAS.Resources.Serial

/- WeightRouterEOFListOutput -/

namespace MatchingPTAS.WeightBlocks
open CausalCall UnknownLength Resources Resources.Serial Resources.Serial.ProbeWires Finset Improvement
variable {n v:ℕ}

def arrayReturnWork (n W v L m:ℕ) :=m^2*(18*v+6*indexBits W+9)+W*n*arrayIteration n m v (indexBits (L^2*W)) L+
  m*(m*(6*v))+m^2*(6*v+6*indexBits W+6)

def arrayReturn (ids:n≤2^v) (W L:ℕ) (xs:List (Record n)) :=
  let base:=canonicalRows ids (indexBits W) xs
  let solved:=arrayLoop ids (bufferBank xs) inputUnits (indexBits (L^2*W)) L base.result (W*n) [] 0
  let selected:=gateFilter (fun r:Record n=>inArray ids solved.result r.edge) xs
  let answer:=distinctRows ids (indexBits W) selected.result
  (⟨answer.result,base.gates+solved.gates+selected.gates+answer.gates⟩:WithGates (List (Record n)))

theorem array_return (ids:n≤2^v) (G:GraphInput n) (W L:ℕ) (integer:IntegerInput G W)
    (xs:List (Record n)) (source:∀x∈xs,x∈G.records) :
    let q:=arrayReturn ids W L xs
    q.result=(maskOutput ids W L xs).result ∧ q.gates≤arrayReturnWork n W v L xs.length := by
  intro q
  let bank:=bufferBank xs
  let u:=indexBits (L^2*W)
  let E:=edgeSet xs.toFinset
  let M:=fastDecode E (retainedWeight bank inputUnits) L (W*n) ∅
  have ec:E.card≤xs.length:=card_image_le.trans (List.toFinset_card_le _)
  have fit:L^2*W<2^u:=Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  have weights:∀e,retainedWeight bank inputUnits e≤W:=known_units_bound G W integer _ (fun y h=>source y (buffer_rows xs ▸ h))
  have narrow (x)(hx:x∈xs):recordBound (indexBits W) x:=integer_record_fields W G integer x (source x hx)
  obtain ⟨base,gates⟩:=canonical_rows ids (indexBits W) G xs source narrow
  have initial:edgeArray (∅:Finset (Edge n))=[]:=by simp [edgeArray]
  let out:=arrayLoop ids bank inputUnits u L (canonicalRows ids (indexBits W) xs).result (W*n) [] 0
  have solve:out.result=edgeArray M ∧ out.gates≤W*n*arrayIteration n xs.length v u L:=by
    dsimp only [out];rw [base,←initial]
    simpa only [Nat.zero_add] using array_loop ids bank inputUnits u W L E ∅ (empty_subset _) ec weights fit (W*n) 0
  have ordinary: (solveArchive ids bank inputUnits u L E (W*n) ∅ 0).result=M:=(solve_archive ids bank inputUnits u W L xs.length E ∅ ec (empty_subset _) (W*n) 0 weights fit).1
  have msub:M⊆E:=by
    dsimp only [M];rw [fastDecode_eq]
    exact (decode_complete E ∅ (retainedWeight bank inputUnits) L 0 (fun T _ gap=>by
      have pos:(0:ℝ)≤(Improvement.value (retainedWeight bank inputUnits) T:ℝ):=by positivity
      simp only [Improvement.value,sum_empty,Nat.cast_zero,add_zero] at gap
      exact (not_lt_of_ge pos gap).elim) (W*n) ∅ ⟨empty_subset _,by intro v e he;simp at he⟩
      (by simp [Improvement.value]) (by norm_num)).1.1
  have count:out.result.length≤xs.length:=by rw [solve.1,length_edgeArray];exact (card_le_card msub).trans ec
  let keep:=fun r:Record n=>inArray ids out.result r.edge
  have bit (r:Record n): (keep r).result=decide (r.edge∈M) ∧ (keep r).gates≤xs.length*(6*v):=by
    have e:=in_array ids out.result r.edge
    exact ⟨e.1.trans (by rw [solve.1];simp),(e.2.trans (Nat.mul_le_mul_right _ count))⟩
  let selected:=gateFilter keep xs
  have sel:=gate_filter keep xs (xs.length*(6*v)) (fun r _=>(bit r).2)
  have eq:selected.result=xs.filter (fun r=>decide (r.edge∈M)):=sel.1.trans (List.filter_congr (fun r _=>(bit r).1))
  have small:selected.result.length≤xs.length:=eq ▸ List.length_filter_le _ _
  obtain ⟨dedup,cost⟩:=distinct_rows ids (indexBits W) selected.result (fun x h=>narrow x (List.mem_filter.mp (eq ▸ h)).1)
  have projected: (maskOutput ids W L xs).result=(xs.filter (fun r=>decide (r.edge∈M))).dedup:=by
    let test:=fun r:Record n=>decide (r.edge∈M)
    change (maskedLabels ids (indexBits W) xs ((xs.map Record.edge).map (fun e=>decide (e∈(solveArchive ids bank inputUnits u L E (W*n) ∅ 0).result)))).result=_
    rw [ordinary]
    have mask:readMask xs ((xs.map Record.edge).map (fun e=>decide (e∈M)))=xs.filter test:=by
      simp only [List.map_map,Function.comp_def];simpa [test] using read_mask xs test []
    change (distinctRows ids (indexBits W) (readMask ..)).result=_
    rw [mask];exact (distinct_rows ids (indexBits W) (xs.filter test) (fun r h=>narrow r (List.mem_filter.mp h).1)).1
  exact ⟨dedup.trans ((congrArg List.dedup eq).trans projected.symm),
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add gates solve.2) sel.2)
      (cost.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 2)))⟩

end MatchingPTAS.WeightBlocks
