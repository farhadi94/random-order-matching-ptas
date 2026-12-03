import MatchingPTAS.ResourceScratchPool
import MatchingPTAS.ResourceSerialRun
import MatchingPTAS.WeightRouterEOFBranches
import MatchingPTAS.WeightRouterEOFBuffers
import MatchingPTAS.WeightRouterEOFFairRows
import MatchingPTAS.WeightSerialBuffer
-- BEGIN WeightRouterEOFSelectionSpace

/-! Temporary buffers and record movement for extracting weighted
labels. Scans for repeated labels proceed backwards through the filtered
array. A suffix of this array is represented by its starting index. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n v : ℕ}

def selectionCodec (ids:n≤2^v) (B slots:ℕ) :
    Codec {s:List (SmallRecord n B) // s.length≤slots} ((v+v+(B+B)+1)*slots) :=
  listRegisters ⟨packRecord ids,packRecord_injective ids⟩ slots

def narrowSource (B:ℕ) (xs:List (Record n)) (ok:∀x∈xs,recordBound B x) :=
  xs.attach.map (fun x : {r : Record n // r∈xs}=>(⟨x.val,(ok x.val x.property).1,(ok x.val x.property).2⟩:SmallRecord n B))

theorem selection_buffers (B:ℕ) (xs:List (Record n)) (S:Finset (Edge n)) (ok:∀x∈xs,recordBound B x) :
    let keep:=xs.filter (fun r=>r.edge∈S)
    ∀s∈[xs,keep,chosenRows xs S],∃r:{rs:List (SmallRecord n B) // rs.length≤xs.length},r.val.map Subtype.val=s := by
  intro keep s hs
  have cut:keep.Sublist xs:=List.filter_sublist
  have sub:s.Sublist xs:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact List.Sublist.refl _
    · exact cut
    · exact (List.dedup_sublist keep).trans cut
  have fit (x)(hx:x∈s):recordBound B x:=ok x (sub.subset hx)
  refine ⟨⟨narrowSource B s fit,by exact ((List.length_map (as:=s.attach) _).trans (List.length_attach (l:=s))).le.trans sub.length_le⟩,?_⟩
  simpa only [narrowSource,List.map_map,Function.comp_def] using List.attach_map_subtype_val s

def distinctVisits : ℕ→ℕ
  | 0=>0
  | k+1=>distinctVisits k+(k+2)

theorem distinct_visits (k:ℕ) : distinctVisits k≤2*k^2:=by
  induction k with
  | zero=>simp [distinctVisits]
  | succ k ih=>rw [distinctVisits];nlinarith

def selectionVisits (xs:List (Record n)) (es:List (Edge n)) :=
  let keep:=xs.filter (fun r=>r.edge∈es.toFinset)
  xs.length*(es.length+2)+distinctVisits keep.length+xs.length

theorem selection_bit_work (ids:n≤2^v) (B:ℕ) (xs:List (Record n)) (es:List (Edge n))
    (fit:∀x∈xs,recordBound B x) (small:es.length≤xs.length) :
    (lookupSelected ids B xs es).gates+selectionVisits xs es*(v+v+(B+B)+1)≤
      xs.length^2*(12*v+6*B+9)+3*(xs.length+1)^2*(v+v+(B+B)+1) := by
  let keep:=xs.filter (fun r=>r.edge∈es.toFinset)
  have len:keep.length≤xs.length:=List.length_filter_le _ _
  have loops:=distinct_visits keep.length
  have bound:selectionVisits xs es≤3*(xs.length+1)^2:=by
    change xs.length*(es.length+2)+distinctVisits keep.length+xs.length≤_
    apply (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right small 2))
      (loops.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len 2)))) _).trans
    nlinarith
  exact Nat.add_le_add (materialized_child_cost ids B xs es fit small).2.2 (Nat.mul_le_mul_right _ bound)

end MatchingPTAS.WeightBlocks



-- BEGIN WeightRouterEOFMask

/-! The known-range decoder stores an incumbent mask with one bit per
physical edge occurrence. Its first bits correspond, in order, to the
permanent records. Extracting the weighted return labels reads those
bits sequentially and removes repeated physical records. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial Finset
variable {n v:ℕ}

def readMask {α:Type} : List α → List Bool → List α
  | [],_=>[]
  | _::_,[]=>[]
  | x::xs,c::cs=>if c then x::readMask xs cs else readMask xs cs

theorem read_mask {α:Type} (xs:List α) (p:α→Bool) (rest:List Bool) :
    readMask xs (xs.map p++rest)=xs.filter p:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,List.cons_append,readMask,List.filter_cons,ih]

def observedMask {α:Type} [DecidableEq α] (rs:List α) (s:PoolSet rs) :=
  List.ofFn (fun i:Fin rs.length=>decide (i∈poolSlots rs s))

theorem observed_mask {α:Type} [DecidableEq α] (rs:List α) (s:PoolSet rs) :
    observedMask rs s=rs.map (fun x=>decide (x∈s.val)):=by
  simp only [observedMask,poolSlots,mem_filter,mem_univ,true_and]
  exact List.ofFn_getElem_eq_map rs (fun x=>decide (x∈s.val))

def maskedLabels (ids:n≤2^v) (B:ℕ) (xs:List (Record n)) (bs:List Bool) :=
  let keep:=readMask xs bs
  let z:=distinctRows ids B keep
  (⟨z.result,xs.length+z.gates⟩:WithGates (List (Record n)))

theorem frame_mask_labels {k cap h:ℕ} (ids:n≤2^v) (B:ℕ) (s:Frame n k cap h) (M:PoolSet (pool s))
    (fit:∀x∈retained (fun j:Fin k=>s.boxes[j.val]),recordBound B x) :
    let xs:=retained (fun j:Fin k=>s.boxes[j.val])
    let z:=maskedLabels ids B xs (observedMask (pool s) M)
    z.result=chosenRows xs M.val ∧ z.result.length≤xs.length ∧ z.gates≤xs.length+xs.length^2*(6*v+6*B+6) := by
  intro xs z
  let p:=fun x:Record n=>decide (x.edge∈M.val)
  have keep : readMask xs (observedMask (pool s) M)=xs.filter p:=by
    rw [observed_mask]
    simp only [pool,List.map_append,List.map_map,Function.comp_def]
    exact read_mask xs p _
  have valid (x)(hx:x∈readMask xs (observedMask (pool s) M)):recordBound B x:=fit x (List.mem_filter.mp (keep ▸ hx)).1
  have spec:=distinct_rows ids B _ valid
  have l:(readMask xs (observedMask (pool s) M)).length≤xs.length:=keep ▸ List.length_filter_le _ _
  refine ⟨spec.1.trans (congrArg List.dedup keep),?_,?_⟩
  · rw [show z.result=_ from spec.1]
    exact ((List.dedup_sublist _).length_le).trans l
  · exact Nat.add_le_add_left (spec.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 2))) _

end MatchingPTAS.WeightBlocks



-- BEGIN WeightRouterEOFKnownReturns

/-! The known-range archive and the fitting buffer both return original
integer records. Here the input to the label extractor is the incumbent
membership mask computed by the actual edge decoder. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial CausalCall Finset UnknownLength
variable {n v:ℕ}

theorem integer_record_fields (W:ℕ) (G:GraphInput n) (small:IntegerInput G W) (r:Record n) (seen:r∈G.records) :
    recordBound (indexBits W) r:=by
  obtain ⟨he,wt⟩:=(G.mem_records r).mp seen
  obtain ⟨z,val,_,bound⟩:=small _ he
  have digits:z<2^indexBits W:=bound.trans_lt (Nat.lt_pow_succ_log_self (b:=2) (by decide) W)
  have one:1<2^indexBits W:=Nat.one_lt_two_pow (by unfold indexBits;omega)
  unfold recordBound Fits
  rw [wt,val];simpa using And.intro digits one

private theorem finish_sub {k cap:ℕ} (bank:Bank n k cap) (units:Record n→ℕ) (L W:ℕ) :
    finishBank bank units L W⊆retainedGraph bank :=
  (decode_complete (retainedGraph bank) ∅ (retainedWeight bank units) L 0
    (fun M _ gap=>by
      have pos:(0:ℝ)≤(Improvement.value (retainedWeight bank units) M:ℝ):=by positivity
      simp only [Improvement.value,sum_empty,Nat.cast_zero,add_zero] at gap
      exact (not_lt_of_ge pos gap).elim) (W*n) ∅
    ⟨empty_subset _,by intro v e he;simp at he⟩ (by simp [Improvement.value]) (by norm_num)).1.1

theorem measured_frame_return {k cap h:ℕ} (ids:n≤2^v) (code:CopyCode n k cap h) (s:Frame n k cap h)
    (G:GraphInput n) (integer:IntegerInput G code.weightBound) (units:code.units=inputUnits)
    (seen:∀r∈retained (fun j:Fin k=>s.boxes[j.val]),r∈G.records)
    (u:ℕ) (fits:code.radius^2*code.weightBound<2^u) :
    let xs:=retained (fun j:Fin k=>s.boxes[j.val])
    let decoder:=eofWork ids code s u
    let B:=indexBits code.weightBound
    ∃m:PoolSet (pool s),m.val=decoder.result ∧
      let labels:=maskedLabels ids B xs (observedMask (pool s) m)
      labels.result=frameRows code (some s) ∧ labels.result.length≤xs.length ∧
      decoder.gates+labels.gates≤code.weightBound*n*(((n+1)^code.radius+1)*probeGates n k cap v u code.radius (2*k*cap))+
        (xs.length+xs.length^2*(6*v+6*B+6)) := by
  intro xs decoder B
  obtain ⟨same,work⟩:=physical_eof ids code s G integer units seen u fits
  let bank:Bank n k cap:=fun j=>s.boxes[j.val]
  let m:PoolSet (pool s):=⟨decoder.result,(same.trans (unpackFrame_eq code s)) ▸ (finish_sub bank code.units code.radius code.weightBound).trans (permanent_pool s)⟩
  obtain ⟨eq,len,bound⟩:=frame_mask_labels ids B s m (fun r hr=>integer_record_fields _ G integer r (seen r hr))
  refine ⟨m,rfl,?_,len,Nat.add_le_add work bound⟩
  change _=chosenRows xs (finishBank bank code.units code.radius code.weightBound)
  exact eq.trans (congrArg (chosenRows xs) (same.trans (unpackFrame_eq code s)))

theorem measured_buffer_return (ids:n≤2^v) (W L u:ℕ) (G:GraphInput n) (integer:IntegerInput G W)
    (xs:List (Record n)) (seen:∀r∈xs,r∈G.records) (fits:L^2*W<2^u) :
    let E:=edgeSet xs.toFinset
    let decoder:=solveArchive ids (bufferBank xs) inputUnits u L E (W*n) ∅ 0
    let B:=indexBits W
    ∃m:PoolSet (xs.map Record.edge),m.val=decoder.result ∧
      let labels:=maskedLabels ids B xs (observedMask (xs.map Record.edge) m)
      labels.result=chosenRows xs (bufferAnswer L W xs) ∧ labels.result.length≤xs.length ∧
      decoder.gates+labels.gates≤W*n*(((n+1)^L+1)*probeGates n 1 xs.length v u L xs.length)+
        (xs.length+xs.length^2*(6*v+6*B+6)) := by
  intro E decoder B
  obtain ⟨same,pay⟩:=buffer_circuit ids G W L u integer xs seen fits
  have edge_eq:edgeSet xs.toFinset=(xs.map Record.edge).toFinset:=by ext e;simp [edgeSet]
  let m:PoolSet (xs.map Record.edge):=⟨decoder.result,same ▸ edge_eq ▸ (buffer_feasible L W xs).1⟩
  let pred:=fun r:Record n=>decide (r.edge∈m.val)
  have keep:readMask xs (observedMask (xs.map Record.edge) m)=xs.filter pred:=by
    rw [observed_mask,List.map_map]
    simpa only [List.append_nil,Function.comp_def,pred] using read_mask xs pred []
  have valid (x)(hx:x∈readMask xs (observedMask (xs.map Record.edge) m)):recordBound B x:=
    integer_record_fields _ G integer x (seen _ (List.mem_filter.mp (keep ▸ hx)).1)
  have spec:=distinct_rows ids B _ valid
  have leLength:(readMask xs (observedMask (xs.map Record.edge) m)).length≤xs.length:=keep ▸ List.length_filter_le _ _
  refine ⟨m,rfl,spec.1.trans (by rw [keep];exact congrArg (chosenRows xs) same),?_,?_⟩
  · rw [show (maskedLabels ids B xs (observedMask _ m)).result=_ from spec.1]
    exact ((List.dedup_sublist _).length_le).trans leLength
  · exact Nat.add_le_add pay (Nat.add_le_add_left (spec.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left leLength 2))) _)

end MatchingPTAS.WeightBlocks



-- BEGIN WeightRouterEOFSource

/-! A single labeled archive decoder suffices at all three terminal
branches. On a known-range frame, flattening the permanent slots into
one bank preserves every retained integer edge weight and the original
tie order. The evidence below also identifies all the scanned records
with the processed child input. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength Finset CausalCall
variable {n:ℕ}

structure ReturnSource {A:Labeled n} (D:ChildArrayDecoder A) (W:ℕ) where
  rows : A.core.State→List (Record n)
  radius : A.core.State→ℕ
  source : ∀xs,∀s∈(A.core.read A.core.start xs).support,∀r∈rows s,r∈xs
  correct : ∀s,∀G:GraphInput n,IntegerInput G W→(∀r∈rows s,r∈G.records)→
    chosenRows (rows s) (bufferAnswer (radius s) W (rows s))=D.rows s
  rowsLimit : ℕ
  radiusLimit : ℕ
  limits : ∀xs,∀s∈(A.core.read A.core.start xs).support,(rows s).length≤rowsLimit ∧ radius s≤radiusLimit

theorem flat_archive {k cap:ℕ} (bank:Bank n k cap) (L W:ℕ) (G:GraphInput n)
    (integer:IntegerInput G W) (ok:∀x∈retained bank,x∈G.records) :
    bufferAnswer L W (retained bank)=finishBank bank inputUnits L W := by
  have eq:retainedWeight (bufferBank (retained bank)) inputUnits =retainedWeight bank inputUnits:=by
    funext e;simp [retainedWeight,buffer_rows]
  have selected:=buffer_value G integer (retained bank) ok
  have edge_eq:edgeSet (retained bank).toFinset=retainedGraph bank:=by ext e;simp [retainedGraph,edgeSet]
  unfold finishBank bufferAnswer
  rw [edge_eq,←selected,eq]

def emptySource (W:ℕ) : ReturnSource (archiveRows (fun (_:Bank n 0 0) _ _=>false) (fun _=>1) 0 0) W where
  rows:=fun _=>[];radius:=fun _=>0
  source:=by simp
  correct:=by intro s _ _ _;rfl
  rowsLimit:=0;radiusLimit:=0;limits:=by intro xs s hs;exact ⟨le_rfl,le_rfl⟩

private theorem flat_rows_length {k cap:ℕ} (bank:Bank n k cap) : (retained bank).length≤k*cap:=by
  let js:=List.finRange k
  have all:=List.sum_le_card_nsmul (js.map (fun i=>(bank i).rows.length)) cap (by
    intro z hz;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz;exact (bank j).rows_le)
  simpa [retained,js,List.length_flatMap,Function.comp_def] using all

def fairSource {k cap d c:ℕ} (code:CopyCode n k cap d) (guard:Frame n k cap d→Bool)
    (colors:CoinPlan (Vector (Finset (Fin n)) d) c) (ss:List (Resources.Window k×Resources.Request)) (N t W:ℕ)
    (units:code.units=inputUnits) (bound:code.weightBound=W) :
    ReturnSource (fairRows code guard colors ss N t) W where
  rows:=fun s=>s.2.elim [] (fun f=>retained (fun j:Fin k=>f.boxes[j.val]))
  radius:=fun _=>code.radius
  source:=by
    intro xs s live r hr
    cases hf:s.2 with
    | none=>simp [hf] at hr
    | some f=>
      have past:=fair_prefix_support code guard colors ss N t xs live
      have rows:=known_frame_provenance guard code colors.law (drawPlan N ss) xs s past f hf
      simp only [hf,Option.elim_some,retained,List.mem_flatMap] at hr
      obtain ⟨j,_,hit⟩:=hr;exact (rows j).1 r hit
  correct:=by
    intro s G integer seen
    change _=frameRows code s.2
    cases hf:s.2 with
    | none=>rfl
    | some f=>
      let bank:Bank n k cap:=fun j=>f.boxes[j.val]
      have covers:∀r∈retained bank,r∈G.records:=by simpa only [hf,Option.elim_some] using seen
      change chosenRows (retained bank) (bufferAnswer code.radius W (retained bank))=chosenRows (retained bank) (finishBank bank code.units code.radius code.weightBound)
      rw [units,bound,flat_archive bank _ _ G integer covers]
  rowsLimit:=k*cap
  radiusLimit:=code.radius
  limits:=by
    intro xs s hs
    refine ⟨?_,le_rfl⟩
    cases s.2 with | none=>exact Nat.zero_le _ | some f=>exact flat_rows_length _

def bankSource {d:ℕ} (children:Fin d→Labeled n) (N:Fin d→ℕ) (pick:ℕ→Fin d) (cap L W:ℕ)
    (D:∀i,ChildArrayDecoder (children i)) (src:∀i,ReturnSource (D i) W) :
    ReturnSource (bankRows children N pick cap L W D) W where
  rows:=fun s=>if s.count≤cap then s.buf else (src (pick s.count)).rows (s.branch (pick s.count))
  radius:=fun s=>if s.count≤cap then L else (src (pick s.count)).radius (s.branch (pick s.count))
  source:=by
    intro xs s yes r seen
    let family:=fun j=>(children j).core
    have reached:s∈(bankRead family N cap xs).support:=yes
    by_cases small:s.count≤cap
    · rw [if_pos small,(bank_shape family N cap xs s reached).2] at seen;exact List.mem_of_mem_take seen
    · rw [if_neg small] at seen
      let j:=pick s.count
      have coord: (bankRead family N cap xs).map (fun a=>a.branch j)=(family j).read (family j).start (xs.take (N j)) :=
        (bank_coordinate family N cap xs j (fun _ _ y=>PMF.pure y)).trans (PMF.bind_pure _)
      have h:s.branch j∈((family j).read (family j).start (xs.take (N j))).support:=coord ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨s,reached,rfl⟩
      exact List.mem_of_mem_take ((src j).source _ _ h _ seen)
  correct:=by
    intro s G integer seen
    by_cases small:s.count≤cap
    · simp [small,bankRows]
    · simpa only [bankRows,if_neg small] using (src (pick s.count)).correct (s.branch (pick s.count)) G integer (by simpa [small] using seen)
  rowsLimit:=max cap (univ.sup fun i=>(src i).rowsLimit)
  radiusLimit:=max L (univ.sup fun i=>(src i).radiusLimit)
  limits:=by
    intro xs s yes
    let family:=fun j=>(children j).core
    have reached:s∈(bankRead family N cap xs).support:=yes
    by_cases small:s.count≤cap
    · simp only [if_pos small]
      rw [(bank_shape family N cap xs s reached).2]
      exact ⟨(List.length_take_le _ _).trans (le_max_left ..),le_max_left ..⟩
    · simp only [if_neg small]
      let j:=pick s.count
      have coord:(bankRead family N cap xs).map (fun a=>a.branch j)=(family j).read (family j).start (xs.take (N j)):=
        (bank_coordinate family N cap xs j (fun _ _ y=>PMF.pure y)).trans (PMF.bind_pure _)
      have h:s.branch j∈((family j).read (family j).start (xs.take (N j))).support:=coord ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨s,reached,rfl⟩
      obtain ⟨a,b⟩:=(src j).limits _ _ h
      exact ⟨a.trans ((Finset.le_sup (f:=fun i=>(src i).rowsLimit) (mem_univ j)).trans (le_max_right ..)),
        b.trans ((Finset.le_sup (f:=fun i=>(src i).radiusLimit) (mem_univ j)).trans (le_max_right ..))⟩

private theorem cast_data {α β:Type} (h:α=β) (x:β) : HEq (h.mpr x) x:=by cases h;rfl

private def boundSource {A A':Labeled n} (same:A=A') {D:ChildArrayDecoder A} {D':ChildArrayDecoder A'}
    (eq:HEq D D') {W nr nL:ℕ} (src:{y:ReturnSource D W // y.rowsLimit≤nr ∧ y.radiusLimit≤nL}) :
    {y:ReturnSource D' W // y.rowsLimit≤nr ∧ y.radiusLimit≤nL}:=by cases same;cases eq;exact src

private def boundedSource (N threshold L W:ℕ) (big:ℕ→Labeled n) (D:∀j,ChildArrayDecoder (big j))
    (data:∀j,ReturnSource (D j) W) :
    {r:ReturnSource (horizonRows threshold L W big N D) W //
      r.rowsLimit≤max (2*n*threshold) (data (min N (n*n))).rowsLimit ∧ r.radiusLimit≤max L (data (min N (n*n))).radiusLimit}:=by
  by_cases small:N≤2*n*threshold
  · have choice:N.decLe (2*n*threshold)=isTrue small:=Subsingleton.elim _ _
    simp only [horizonRows,byHorizon,choice,id_eq]
    refine boundSource (A:=bufferedBranch n (2*n*threshold) L W) (A':=byHorizon n threshold L W big N)
      (by simp [byHorizon,small]) ?_ ⟨bankSource (d:=1) _ (fun _=>0) (fun _=>0) _ _ W _ (fun _=>emptySource W),?_⟩
    · simp only [horizonRows,byHorizon,choice,id_eq];exact (cast_data _ _).symm
    · change max (2*n*threshold) (univ.sup (fun _:Fin 1=>0))≤_ ∧ max L (univ.sup (fun _:Fin 1=>0))≤_
      simp
  · have choice:N.decLe (2*n*threshold)=isFalse small:=Subsingleton.elim _ _
    simp only [horizonRows,byHorizon,choice,id_eq]
    refine boundSource (A:=big (min N (n*n))) (A':=byHorizon n threshold L W big N)
      (by simp [byHorizon,small]) ?_ ⟨data _,le_max_right ..,le_max_right ..⟩
    simp only [horizonRows,byHorizon,choice,id_eq];exact (cast_data _ _).symm

def horizonSource (N threshold L W:ℕ) (big:ℕ→Labeled n) (D:∀j,ChildArrayDecoder (big j))
    (data:∀j,ReturnSource (D j) W) : ReturnSource (horizonRows threshold L W big N D) W:=
  (boundedSource N threshold L W big D data).val

theorem horizon_source_limits (N threshold L W:ℕ) (big:ℕ→Labeled n) (D:∀j,ChildArrayDecoder (big j))
    (data:∀j,ReturnSource (D j) W) :
    let r:=horizonSource N threshold L W big D data
    r.rowsLimit≤max (2*n*threshold) (data (min N (n*n))).rowsLimit ∧
    r.radiusLimit≤max L (data (min N (n*n))).radiusLimit :=(boundedSource N threshold L W big D data).property

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open WeightBlocks
def fairSourcePlan {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b) (I n h Q threshold s e retries:ℕ) :
    ReturnSource (fairEOFDecoder t hb I n h Q threshold s e retries) (b^b):=by
  apply bankSource
  intro j
  apply horizonSource
  intro N
  exact fairSource _ _ _ _ _ _ _ rfl rfl
theorem fair_source_limits {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold s e retries:ℕ) :
    let a:=t.program I n scoreDen
    let r:=fairSourcePlan t hb I n h Q threshold s e retries
    r.rowsLimit≤max (2*n*(b^b*b*level b n h)) (max (2*n*threshold) (a.K*t.capacity I n)) ∧
    r.radiusLimit≤max e (max s a.decoderRadius) := by
  intro a r
  constructor
  · apply max_le (le_max_left ..)
    apply Finset.sup_le
    intro j _
    exact (horizon_source_limits _ _ _ _ _ _ _).1.trans (le_max_right ..)
  · apply max_le (le_max_left ..)
    apply Finset.sup_le
    intro j _
    exact (horizon_source_limits _ _ _ _ _ _ _).2.trans (le_max_right ..)

end MatchingPTAS.CausalCall


end


-- BEGIN WeightRouterEOFChild

/-! One physical implementation for the returned weighted labels. It
runs the integer local decoder on the selected child's retained records
and reads the corresponding incumbent mask, using the same code for
the fitting buffer and for the collection of permanent archive slots. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength Finset CausalCall
variable {n v:ℕ}

def maskOutput (ids:n≤2^v) (W L:ℕ) (xs:List (Record n)) :=
  let u:=indexBits (L^2*W)
  let set:=(solveArchive ids (bufferBank xs) inputUnits u L (edgeSet xs.toFinset) (W*n) ∅ 0)
  let mask:=(xs.map Record.edge).map (fun e=>decide (e∈set.result))
  let label:=maskedLabels ids (indexBits W) xs mask
  (⟨label.result,set.gates+label.gates⟩:WithGates (List (Record n)))

def recoverLimit (n v W L m:ℕ) :=
  W*n*(((n+1)^L+1)*probeGates n 1 m v (indexBits (L^2*W)) L m)+
  (m+m^2*(6*v+6*indexBits W+6))

theorem mask_output (ids:n≤2^v) (W L:ℕ) (xs:List (Record n)) (G:GraphInput n)
    (integer:IntegerInput G W) (seen:∀x∈xs,x∈G.records) :
    (maskOutput ids W L xs).result=chosenRows xs (bufferAnswer L W xs) ∧
    (maskOutput ids W L xs).gates≤recoverLimit n v W L xs.length := by
  let u:=indexBits (L^2*W)
  have small:L^2*W<2^u:=Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  obtain ⟨mask,which,equal,_,paid⟩:=measured_buffer_return ids W L u G integer xs seen small
  unfold maskOutput recoverLimit
  rw [observed_mask,which] at equal paid
  exact ⟨equal,paid⟩

theorem selected_child {A:Labeled n} {D:ChildArrayDecoder A} {W:ℕ} (r:ReturnSource D W)
    (ids:n≤2^v) (G:GraphInput n) (integer:IntegerInput G W) (xs:List (Record n)) (source:∀x∈xs,x∈G.records)
    (s:A.core.State) (live:s∈(A.core.read A.core.start xs).support) :
    let raw:=r.rows s
    let run:=maskOutput ids W (r.radius s) raw
    run.result=D.rows s ∧ run.gates≤recoverLimit n v W (r.radius s) raw.length := by
  intro raw run
  have orig (x)(hx:x∈raw):x∈G.records:=source x (r.source xs s live x hx)
  have one:=mask_output ids W (r.radius s) raw G integer orig
  exact ⟨one.1.trans (r.correct s G integer orig),one.2⟩

end MatchingPTAS.WeightBlocks


end
