import MatchingPTAS.WeightRouterPreparedSource
import MatchingPTAS.WeightRouterEOFListDecoder

/-! Scratch used for the subset and region addresses and one installed ambient edge.
Each bit below is an actual output of the word program used to produce the address. -/
namespace MatchingPTAS.Resources.Serial
open Finset Improvement WeightBlocks ProbeWires UnknownLength.SelectorWires

def digitWires {w:ℕ} (base:Word w) : ℕ→Word w→List Bool
  | 0,_=>[]
  | j+1,x=>divideBits base x++digitWires base j (divide base x).result.1

@[simp] theorem digit_length {w:ℕ} (base:Word w) (j:ℕ) (x:Word w) :
    (digitWires base j x).length=(radix base j x).gates:=by
  induction j generalizing x with
  |zero=>rfl
  |succ j ih=>simp [digitWires,radix,ih]

private theorem flat_fin_length {a:ℕ} (row:Fin a→List Bool) :
    ((List.finRange a).flatMap row).length=∑i,(row i).length:=by
  rw [List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]

def maskAddressWires {n:ℕ} (es:List (Edge n)) (z:Fin (2^es.length)) :=
  let w:=es.length+2
  let d:=fromNat w 2
  let start:=fromNat w z.val
  let digits:=radix d es.length start
  digitWires d es.length start++(List.finRange es.length).flatMap (fun i=>same (digits.result i) (fromNat w 1))

theorem address_registers {n:ℕ} (es:List (Edge n)) (z:Fin (2^es.length)) :
    (maskAddressWires es z).length=(addressMask es z).gates:=by
  simp only [maskAddressWires,List.length_append,digit_length,flat_fin_length,same_len];rfl

def decodedVertexWires {n v:ℕ} (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) :=
  let w:=navigationWidth v L
  let d:=fromNat w (n+1)
  let addr:=fromNat w z.val
  let digits:=radix d L addr
  let raw:=(unsortedVertices ids L z).result
  digitWires d L addr++(List.finRange L).flatMap (fun i=>ltBits (digits.result i) (fromNat w n))++
    (List.finRange n).flatMap (fun x=>seekKey (vertexKey ids x) (vertexKey ids) raw)

private theorem filter_cash {α:Type} (q:α→WithGates Bool) (ls:List α) :
    (gateFilter q ls).gates=(ls.map (fun x=>(q x).gates)).sum:=by
  induction ls with |nil=>rfl |cons a as ih=>simp only [gateFilter,List.map_cons,List.sum_cons,ih]

theorem vertex_registers {n v:ℕ} (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) :
    (decodedVertexWires ids L z).length=(vertexArray ids L z).gates ∧
    (decodedVertexWires ids L z).length≤vertexAddressWork n v L:=by
  let w:=navigationWidth v L
  let d:=radix (fromNat w (n+1)) L (fromNat w z.val)
  let raw:=(unsortedVertices ids L z).result
  have label (i:Fin L):(ltBits (d.result i) (fromNat w n)).length=
      (vertexDigit n ((Nat.lt_succ_self _).trans (addressSafe ids L)) (d.result i)).gates:=by
    rw [lt_len,(below_spec ..).2,(vertex_digit ..).2]
  have visit (x:Fin n):(seekKey (vertexKey ids x) (vertexKey ids) raw).length=(scanVertex ids raw x).gates:=by
    simpa only [Nat.zero_add,scanVertex] using seekKey_len (vertexKey ids x) (vertexKey ids) raw 0
  have bill: (gateFilter (scanVertex ids raw) (List.finRange n)).gates=∑i:Fin n,(scanVertex ids raw i).gates:=by
    rw [filter_cash,←List.ofFn_eq_map,List.sum_ofFn]
  have eq:(decodedVertexWires ids L z).length=(vertexArray ids L z).gates:=by
    simp only [decodedVertexWires,List.length_append,flat_fin_length,digit_length]
    change d.gates+(∑i:Fin L,(ltBits (d.result i) (fromNat w n)).length)+
      (∑i:Fin n,(seekKey (vertexKey ids i) (vertexKey ids) raw).length)=
      d.gates+_+(gateFilter (scanVertex ids raw) (List.finRange n)).gates
    simp only [label,visit,bill]
    rfl
  exact ⟨eq,eq ▸ (vertex_array ..).2⟩

def updateEdgeWires {n v:ℕ} (ids:n≤2^v) (vs:Vertices n) (old rows:List (Edge n)) (e:Edge n) :=
  seekKey (edgeKey ids e) (edgeKey ids) old++installedWires ids vs rows e (inArray ids old e).result

theorem edge_update_registers {n v:ℕ} (ids:n≤2^v) (vs:Vertices n) (old rows:List (Edge n)) (e:Edge n) :
    (updateEdgeWires ids vs old rows e).length=(maskRow ids vs old rows e).gates ∧
    (updateEdgeWires ids vs old rows e).length≤old.length*(6*v)+(vs.rows.length*(3*v)+rows.length*(6*v)+3):=by
  have a:(seekKey (edgeKey ids e) (edgeKey ids) old).length=(inArray ids old e).gates:=by
    simpa only [Nat.zero_add,inArray] using seekKey_len (edgeKey ids e) (edgeKey ids) old 0
  obtain ⟨_,eq,le⟩:=installed_bit ids vs rows e (inArray ids old e).result
  simp only [updateEdgeWires,List.length_append,a,eq]
  exact ⟨rfl,Nat.add_le_add (in_array ids old e).2 le⟩


def localAddressWires {n:ℕ} (es:List (Edge n)) :=
  (List.finRange (2^es.length)).flatMap (maskAddressWires es)

theorem local_address_length {n:ℕ} (T:Finset (Edge n)) :
    (localAddressWires (edgeArray T)).length=2^(edgeArray T).length*cursorWork (edgeArray T).length:=by
  let s:=(edgeArray T).length
  have each (j:Fin (2^s)):(maskAddressWires (edgeArray T) j).length=cursorWork s:=by
    rw [address_registers]
    simpa only [s,cursorWork,Nat.add_assoc] using (address_mask T j).2
  simp only [localAddressWires,flat_fin_length,each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rfl

/-- The old probe records all gate outputs except for the additional address
decoders. Index the extra wire blocks by their subset counters. -/
def listProbeWires {n m v:ℕ} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ)
    (E M:Finset (Edge n)) (s:Finset (Fin n)) :=
  let near:=(insideRows ids E s).result
  probe ids bank unit u E M s++localAddressWires (edgeArray near)

theorem list_probe_registers {n m v:ℕ} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u W L:ℕ)
    (E M:Finset (Edge n)) (s:Finset (Fin n)) (sub:M⊆E) (ec:E.card≤m) (rc:s.card≤L)
    (weights:∀e,retainedWeight bank unit e≤W) (room:L^2*W<2^u) :
    let wire:=listProbeWires ids bank unit u E M s
    let proc:=arrayProbe ids bank unit u (edgeArray E) (edgeArray M) (vertexRows s)
    wire.length=proc.gates ∧ wire.length≤tapeMemory L m v u+localCursorWork L:=by
  intro wire proc
  let a:=insideRows ids E s
  let o:=localSolve ids bank unit u a.result
  obtain ⟨an,ag⟩:=array_inside ids E s
  obtain ⟨bn,bg⟩:=array_inside ids M s
  have opt:=array_opt ids bank unit u a.result
  have cc:arrayClosure ids (vertexRows s) (edgeArray M)=closure ids M s:=rfl
  have eq:wire.length=proc.gates:=by
    dsimp only [wire,proc,listProbeWires,arrayProbe]
    rw [List.length_append,probe_len,local_address_length,an,bn,ag,bg,cc]
    simp only [show (arrayOpt ids bank unit u (edgeArray (insideRows ids E s).result)).result=edgeArray o.result from opt.1,
      show (arrayOpt ids bank unit u (edgeArray (insideRows ids E s).result)).gates=_ from opt.2]
    dsimp only [a,o,arrayValue,setValue,regionCheck]
    omega
  exact ⟨eq,eq ▸ (array_probe ids bank unit u W L E M s sub ec rc weights room).2⟩


def edgeWords {n v:ℕ} (ids:n≤2^v) (xs:List (Edge n)) :=
  xs.flatMap (fun e=>true::(highBits (vertexKey ids e.lo)++highBits (vertexKey ids e.hi)))

def vertexWords {n v:ℕ} (ids:n≤2^v) (xs:List (Fin n)) :=
  xs.flatMap (fun i=>true::highBits (vertexKey ids i))

theorem edge_words {n v:ℕ} (ids:n≤2^v) (xs:List (Edge n)) :
    (edgeWords ids xs).length=xs.length*(2*v+1):=by
  induction xs with
  |nil=>simp [edgeWords]
  |cons x xs ih=>
    change ((true::(highBits (vertexKey ids x.lo)++highBits (vertexKey ids x.hi)))++edgeWords ids xs).length=_
    simp only [List.length_cons,List.length_append,high_length,ih,Nat.succ_mul]
    omega

theorem vertex_words {n v:ℕ} (ids:n≤2^v) (xs:List (Fin n)) :
    (vertexWords ids xs).length=xs.length*(v+1):=by
  induction xs with
  |nil=>simp [vertexWords]
  |cons x xs ih=>
    change ((true::highBits (vertexKey ids x))++vertexWords ids xs).length=_
    simp only [List.length_cons,List.length_append,high_length,ih,Nat.succ_mul]
    omega

/-- Held array fields for one region probe, including the ascending ambient
vertex table, the actual current matching, and two candidate matching arrays.
The argument allows an incomplete filtered output buffer in either slot. -/
theorem list_data_registers {n v m L:ℕ} (ids:n≤2^v) (vertices:List (Fin n))
    (E M tmp localA localB:List (Edge n)) (regionSize:vertices.length≤n)
    (base:E.length≤m) (inc:M.length≤m) (out:tmp.length≤m)
    (ca:localA.length≤L^2) (cb:localB.length≤L^2) :
    let held:=vertexWords ids (List.finRange n)++vertexWords ids vertices++
      edgeWords ids E++edgeWords ids M++edgeWords ids tmp++edgeWords ids localA++edgeWords ids localB
    held.length≤6*(2*v+1)*(n+m+L^2+1):=by
  intro held
  have large:v+1≤2*v+1:=by omega
  have span:=Nat.mul_le_mul regionSize large
  have e:=Nat.mul_le_mul_right (2*v+1) base
  have mm:=Nat.mul_le_mul_right (2*v+1) inc
  have tt:=Nat.mul_le_mul_right (2*v+1) out
  have a:=Nat.mul_le_mul_right (2*v+1) ca
  have b:=Nat.mul_le_mul_right (2*v+1) cb
  dsimp only [held]
  simp only [List.length_append,edge_words,vertex_words,List.length_finRange]
  nlinarith only [span,e,mm,tt,a,b,Nat.zero_le (v*n),Nat.zero_le (v*m),Nat.zero_le (v*L^2),
    Nat.zero_le m,Nat.zero_le n,Nat.zero_le (L^2),Nat.zero_le v]


def installSearchWires {n m v:ℕ} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ)
    (E:Finset (Edge n)) (s:Finset (Fin n)) :=
  ProbeWires.install ids bank unit u E s++localAddressWires (edgeArray (insideRows ids E s).result)

/-- Actual bit buffers for a decoder visit, immediately before passing
the incumbent on. The region-address computation, a local test OR local
installation, and one ambient edge update are all charged simultaneously. -/
theorem array_boundary_registers {n v m:ℕ} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (W L:ℕ)
    (addr:Fin ((n+1)^L)) (E M:Finset (Edge n)) (old:M⊆E) (cap:E.card≤m)
    (weights:∀e,retainedWeight bank unit e≤W)
    (raw selected unique:List (Record n)) (ar:raw.length≤m) (as':selected.length≤m) (au:unique.length≤m)
    (tmp left right:List (Edge n)) (atmp:tmp.length≤m) (aleft:left.length≤L^2) (aright:right.length≤L^2)
    (e:Edge n) (outer inner:ℕ) :
    let u:=indexBits (L^2*W)
    let B:=indexBits W
    let s:=region n L addr
    let vs:=vertexRows s
    let matchword:=edgeWords ids (edgeArray E)++edgeWords ids (edgeArray M)++edgeWords ids tmp++
      edgeWords ids left++edgeWords ids right
    let rows:=raw.flatMap (recordLayout v B)++selected.flatMap (recordLayout v B)++unique.flatMap (recordLayout v B)
    let operands:=highBits (fromNat ((v+1)*L+1) outer)++highBits (fromNat (L^2+1) inner)
    let intermediate:=max (listProbeWires ids bank unit u E M s).length (installSearchWires ids bank unit u E s).length
    let data:=vertexWords ids (List.finRange n)++vertexWords ids vs.rows++matchword
    rows.length+operands.length+data.length+(decodedVertexWires ids L addr).length+intermediate+
      (updateEdgeWires ids vs (edgeArray M) left e).length≤listScratchBits n v W L m:=by
  intro u B s vs word rows operands inter data
  have fit:L^2*W<2^u:=Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  have size:s.card≤L:=region_le ..
  have near:(edgeArray (insideRows ids E s).result).length≤L^2:=(domain_registers ids bank unit u L E M old s size).2.2.2.1
  have probes:inter≤tapeMemory L m v u+localCursorWork L:=by
    apply max_le (list_probe_registers ids bank unit u W L E M s old cap size weights fit).2
    dsimp only [installSearchWires]
    rw [List.length_append,local_address_length]
    exact Nat.add_le_add (flat_tapes ids bank unit u W L E M s size cap ((card_le_card old).trans cap) weights fit).2
      (cursor_work_mono near)
  have reg:vs.rows.length=s.card:=by simp [vs,vertexRows]
  have es:(edgeArray E).length≤m:=by simpa only [length_edgeArray] using cap
  have ms:(edgeArray M).length≤m:=by simpa only [length_edgeArray] using (card_le_card old).trans cap
  have fields:data.length≤6*(2*v+1)*(n+m+L^2+1):=by
    simpa only [data,word,List.append_assoc] using list_data_registers ids vs.rows (edgeArray E)
      (edgeArray M) tmp left right (reg ▸ (show s.card≤n by simpa using card_le_univ s)) es ms atmp aleft aright
  have packets:rows.length≤3*((v+v+B+B+1)*m):=by
    dsimp only [rows];simp only [List.length_append,record_layout]
    have x:=Nat.mul_le_mul_right (2*v+2*B+1) ar
    have y:=Nat.mul_le_mul_right (2*v+2*B+1) as'
    have z:=Nat.mul_le_mul_right (2*v+2*B+1) au
    nlinarith only [x,y,z]
  have counts:operands.length=((v+1)*L+1)+(L^2+1):=by simp only [operands,List.length_append,high_length]
  have nav:=(vertex_registers ids L addr).2
  have write:(updateEdgeWires ids vs (edgeArray M) left e).length≤m*(6*v)+(L*(3*v)+L^2*(6*v)+3):=
    (edge_update_registers ids vs _ _ e).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ms)
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (reg ▸ size)) (Nat.mul_le_mul_right _ aleft)) _))
  change _≤localMemory n B L m v u+localCursorWork L+vertexAddressWork n v L+
    m*(6*v)+(L*(3*v)+L^2*(6*v)+3)+6*(2*v+1)*(n+m+L^2+1)
  dsimp only [localMemory]
  omega

end MatchingPTAS.Resources.Serial

namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial Resources.Serial.ProbeWires UnknownLength WeightSparseBank Finset

theorem list_scratch_mono {n W v l R m M:ℕ} (radius:l≤R) (rows:m≤M) :
    listScratchBits n v W l m≤listScratchBits n v W R M:=by
  have bits:indexBits (l^2*W)≤ indexBits (R^2*W):=by unfold indexBits;gcongr
  dsimp only [listScratchBits,localMemory,tapeMemory,localCursorWork,Resources.Serial.cursorWork,
    vertexAddressWork,addressWork,navigationWidth]
  gcongr <;> first | assumption | omega | decide

/-- The size and weight hypotheses of the decoder register theorem on
every genuine job read from a reached directory. -/
theorem reached_array_inputs {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}
    (r:ReturnSource D (b^b)) (hb:1<b) (ids:n≤2^v) (G:GraphInput n)
    (xs:List (Record n)) (actual:∀x∈xs,x∈G.records)
    (s:OrderedDirectory b A.core.State) (live:s.erase∈(run (rules n b) A.core.start (step A) xs).support)
    (i:s.keys.toFinset) :
    let y:=s.states i
    let L:=r.radius y
    let raw:=r.rows y
    (edgeSet raw.toFinset).card≤raw.length ∧
    (∀e,retainedWeight (bufferBank raw) inputUnits e≤b^b) ∧
    (∀x∈raw,recordBound (indexBits (b^b)) x) ∧
    listScratchBits n v (b^b) L raw.length≤listScratchBits n v (b^b) r.radiusLimit r.rowsLimit:=by
  intro y L raw
  have lookup:(lookupKey i.val (materialize s.erase s.keys (fun _ h=>List.mem_toFinset.mpr h))).result=some y:=by
    rw [lookupKey_eq,materialize_lookup s.erase s.keys rfl i.val,dif_pos (show i.val∈s.erase.layout.keys from i.property)];rfl
  have reached:=stored_key_input A xs s.erase live s.keys rfl i.val y lookup
  have all:=key_input_source hb G i.val xs actual
  let graph:=input G b i.val.1 i.val.2
  have int:IntegerInput graph (b^b):=by
    intro e see;obtain ⟨lo,hi,_⟩:=integer_bounds G hb i.val.1 i.val.2 e see
    exact ⟨units b i.val.1 i.val.2 (G.w e),rfl,(show 1≤b by omega).trans lo,hi.le⟩
  have source (x)(h:x∈raw):x∈graph.records:=(all.2 x (r.source _ y reached x h)).1
  have cap:=r.limits _ y reached
  exact ⟨card_image_le.trans (List.toFinset_card_le _),known_units_bound graph (b^b) int _
      (fun x hx=>source x (buffer_rows raw ▸ hx)),
    fun x hx=>integer_record_fields _ graph int x (source x hx),list_scratch_mono cap.2 cap.1⟩

end MatchingPTAS.WeightBlocks

#print axioms MatchingPTAS.CausalCall.public_fair_jobs
#print axioms MatchingPTAS.Resources.Serial.array_boundary_registers
#print axioms MatchingPTAS.WeightBlocks.reached_array_inputs
