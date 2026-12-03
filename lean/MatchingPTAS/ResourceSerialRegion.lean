import MatchingPTAS.ResourceSerialSearch
import MatchingPTAS.ResourceSerialReadView
import MatchingPTAS.ResourceDecoderCost
/-! # A complete costed local improvement test for the installed decoder
The evaluation first scans physical edges for membership in the proposed
region. It checks closure against every incumbent edge and then runs the
subset search and both exact retained-weight reads. -/
namespace MatchingPTAS.Resources.Serial
open Improvement

def vertexRows {n} (s : Finset (Fin n)) : Vertices n := ⟨s.sort (·≤·),by simp⟩
@[simp] theorem vertexRows_set {n} (s : Finset (Fin n)) : (vertexRows s).rows.toFinset=s:=by ext;simp [vertexRows]

def insideRows {n v} (ids : n≤2^v) (B : Finset (Edge n)) (s : Finset (Fin n)) :=
  let r:=filterRows ids (vertexRows s) (edgeArray B) [] 0
  WithGates.mk r.result.toFinset r.gates

theorem inside_rows {n v} (ids : n≤2^v) (B : Finset (Edge n)) (s : Finset (Fin n)) :
    (insideRows ids B s).result=inducedEdges B s ∧
    (insideRows ids B s).gates≤B.card*(2*(n*(3*v))+1) := by
  obtain ⟨out,cost⟩:=filter_rows ids (vertexRows s) (edgeArray B) [] 0
  constructor
  · ext e;simp [insideRows,out,inducedEdges]
  · simpa [insideRows] using cost

def closure {n v} (ids : n≤2^v) (M : Finset (Edge n)) (s : Finset (Fin n)) :=
  let vertices:=vertexRows s
  checkAll (fun e : Edge n=>
    let a:=readVertex ids vertices e.lo
    let b:=readVertex ids vertices e.hi
    let cross:=gXor a.result b.result
    let ok:=gNot cross.result
    ⟨ok.result,a.gates+b.gates+cross.gates+ok.gates⟩) (edgeArray M) 0

theorem closure_spec {n v} (ids : n≤2^v) (M : Finset (Edge n)) (s : Finset (Fin n)) :
    (closure ids M s).result=closedArray M s ∧ (closure ids M s).gates≤M.card*(2*(n*(3*v))+2) := by
  let f:=fun e : Edge n=>
    let a:=readVertex ids (vertexRows s) e.lo;let b:=readVertex ids (vertexRows s) e.hi
    let cross:=gXor a.result b.result;let ok:=gNot cross.result
    WithGates.mk ok.result (a.gates+b.gates+cross.gates+ok.gates)
  have touch (u : Fin n) : (readVertex ids (vertexRows s) u).result=decide (u∈s):=by
    apply Bool.eq_iff_iff.mpr
    simpa [vertexRows] using (read_vertex ids (vertexRows s) u).1
  have eq (e : Edge n) : (f e).result=decide (e.lo∈s ↔ e.hi∈s):=by
    by_cases a:e.lo∈s <;> by_cases b:e.hi∈s <;> simp [f,gXor,gNot,touch,a,b]
  have cap (e : Edge n) : (f e).gates≤2*(n*(3*v))+2:=by
    have a:=(read_vertex ids (vertexRows s) e.lo).2;have b:=(read_vertex ids (vertexRows s) e.hi).2
    simp only [f,gNot,gXor];omega
  obtain ⟨vals,cost⟩:=check_all f (edgeArray M) 0 _ (fun e _=>cap e)
  constructor
  · apply Bool.eq_iff_iff.mpr;change (checkAll f (edgeArray M) 0).result=true ↔ _
    rw [vals,closedArray_spec,List.all_eq_true];simp [eq]
  · simpa [closure,f] using cost

def localSolve {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u : ℕ) (S : Finset (Edge n)) :=
  let xs:=edgeArray S
  explore ids bank unit u xs.get (2^xs.length) le_rfl ∅ 0

def regionCheck {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u : ℕ) (B M : Finset (Edge n)) (s : Finset (Fin n)) : WithGates Bool :=
  let c:=closure ids M s
  let a:=insideRows ids B s;let b:=insideRows ids M s
  let opt:=localSolve ids bank unit u a.result
  let old:=setValue ids bank unit u b.result
  let newVal:=setValue ids bank unit u opt.result
  let inc:=below old.result newVal.result;let ok:=gAnd c.result inc.result
  ⟨ok.result,c.gates+a.gates+b.gates+opt.gates+old.gates+newVal.gates+inc.gates+ok.gates⟩

def probeGates (n k cap v u L H : ℕ) := H*(2*(n*(3*v))+2)+2*H*(2*(n*(3*v))+1)+
  2^(L^2)*maskGates k cap u v (L^2)+2*(L^2)*(k*cap*(6*v)+5*u)+6*u+2

theorem region_check {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u W L H : ℕ) (B M : Finset (Edge n)) (s : Finset (Fin n)) (regionSize : s.card≤L)
    (bc : B.card≤H) (mc : M.card≤H) (weights : ∀e,retainedWeight bank unit e≤W)
    (fits : L^2*W<2^u) :
    (regionCheck ids bank unit u B M s).result=checkRegion B M (retainedWeight bank unit) s ∧
    (regionCheck ids bank unit u B M s).gates≤probeGates n k cap v u L H := by
  let a:=insideRows ids B s;let b:=insideRows ids M s
  let opt:=localSolve ids bank unit u a.result
  obtain ⟨close,closeCost⟩:=closure_spec ids M s
  obtain ⟨sa,ca⟩:=inside_rows ids B s;obtain ⟨sb,cb⟩:=inside_rows ids M s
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

end MatchingPTAS.Resources.Serial
