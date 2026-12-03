import MatchingPTAS.WeightRouterPhysicalFinish
import MatchingPTAS.WeightHorizonSelect
import MatchingPTAS.WeightOuterPolynomial

/- WeightRouterJobReaders -/

/-! The child source is chosen by a word comparison against the
buffer capacity. Once the buffer is full, the public completed-horizon
index selects an actual child in the bank, even when horizons were
paused before end of input. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial Finset UnknownLength
variable {n:ℕ}

structure IndexReader {d:ℕ} (n:ℕ) (pick:ℕ→Fin d) where
  width : ℕ
  room : d≤2^width
  eval : ℕ→WithGates (Word width)
  work : ℕ
  scratch : ℕ
  correct : ∀m≤n*n,val (eval m).result=(pick m).val ∧ (eval m).gates≤work

def singletonIndex (n:ℕ) :IndexReader n (fun _=>(0:Fin 1)) where
  width:=1
  room:=by decide
  eval:=fun _=>⟨zero 1,0⟩
  work:=0
  scratch:=1
  correct:=by simp

def readIndexSlot {d w:ℕ} (query:Word w) :=find query (fun i:Fin d=>fromNat w i.val) (List.finRange d) 0

theorem read_index_slot {d w:ℕ} (lim:d≤2^w) (q:Word w) (k:Fin d) (eq:val q=k.val) :
    (readIndexSlot (d:=d) q).result=some k ∧ (readIndexSlot (d:=d) q).gates≤d*(3*w):=by
  have a:=find_spec q (fun i:Fin d=>fromNat w i.val) (List.finRange d) 0
  have name (i:Fin d):(val (fromNat w i.val)=val q)↔i=k:=by
    rw [eq,fromNat_val _ _ (i.isLt.trans_le lim)];exact Fin.ext_iff.symm
  constructor
  · change (find ..).result=_
    rw [a.1]
    simp_rw [name]
    have search (l:List (Fin d)) (yes:k∈l):l.find? (fun i=>decide (i=k))=some k:=by
      induction l with
      |nil=>simp at yes
      |cons i ls ih=>
        by_cases ok:i=k
        · subst i;simp
        · have rest:k∈ls:=(List.mem_cons.mp yes).resolve_left (Ne.symm ok)
          simp [List.find?,ok,ih rest]
    exact search _ (List.mem_finRange k)
  · change (find q (fun i:Fin d=>fromNat w i.val) (List.finRange d) 0).gates≤_
    simpa only [Nat.zero_add,List.length_finRange] using a.2

def bufferWord (n cap:ℕ):=indexBits (max cap (n*n))
def fitsBuffer (n cap t:ℕ) :=
  let w:=bufferWord n cap
  let fit:=difference (fromNat w cap) (fromNat w t)
  (⟨fit.result.2,fit.gates⟩:WithGates Bool)

theorem fits_buffer (n cap t:ℕ) (size:t≤n*n) :
    (fitsBuffer n cap t).result=decide (t≤cap) ∧ (fitsBuffer n cap t).gates=6*bufferWord n cap:=by
  let w:=bufferWord n cap
  have safe:max cap (n*n)<2^w:=Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  have result:=difference_spec (fromNat w cap) (fromNat w t)
  refine ⟨Bool.eq_iff_iff.mpr ?_,result.2.2⟩
  change (difference _ _).result.2=true↔decide (t≤cap)=true
  rw [result.1,fromNat_val _ _ ((le_max_left ..).trans_lt safe),fromNat_val _ _ ((size.trans (le_max_right ..)).trans_lt safe),decide_eq_true_eq]

def emptyJob (W:ℕ) :JobReader (emptySource (n:=n) W) where
  read:=fun _=>⟨(0,[]),0⟩
  work:=0
  scratch:=1
  correct:=by intros;exact ⟨rfl,le_rfl⟩

def frameJob {k cap d c} (v:ℕ) (code:CopyCode n k cap d) (guard:Frame n k cap d→Bool)
    (colors:CoinPlan (Vector (Finset (Fin n)) d) c) (ss:List (Resources.Window k×Resources.Request)) (N t W:ℕ)
    (units:code.units=inputUnits) (bound:code.weightBound=W) :
    JobReader (fairSource code guard colors ss N t W units bound) where
  read:=fun s=>
    let rows:=s.2.elim [] (fun f=>((List.finRange k).map (fun i=>f.boxes[i.val].rows)).flatten)
    ⟨(code.radius,rows),k+rows.length*(2*v+2*indexBits W+1)⟩
  work:=k+k*cap*(2*v+2*indexBits W+1)
  scratch:=(k+1)*(indexBits (k+cap+1)+1)+(k*cap+1)*(2*v+2*indexBits W+1)
  correct:=by
    intro xs room s live
    let r:=fairSource code guard colors ss N t W units bound
    have eq:s.2.elim [] (fun f=>((List.finRange k).map (fun i=>f.boxes[i.val].rows)).flatten)=r.rows s:=by
      cases hs:s.2 with
      |none=>simp [r,fairSource,hs]
      |some f=>simp [r,fairSource,hs,retained,List.flatMap_def]
    rw [eq]
    exact ⟨rfl,Nat.add_le_add_left (Nat.mul_le_mul_right _ (r.limits xs s live).1) _⟩

def bankJob {d:ℕ} (v:ℕ) (cs:Fin d→Labeled n) (N:Fin d→ℕ) (pick:ℕ→Fin d) (cap L W:ℕ)
    (D:∀i,ChildArrayDecoder (cs i)) (source:∀i,ReturnSource (D i) W) (kids:∀i,JobReader (source i))
    (ix:IndexReader n pick) :JobReader (bankSource cs N pick cap L W D source) where
  read:=fun s=>
    let check:=fitsBuffer n cap s.count
    if check.result then ⟨(L,s.buf),check.gates+s.buf.length*(2*v+2*indexBits W+1)⟩ else
      let target:=ix.eval s.count
      let found:=readIndexSlot (d:=d) target.result
      match found.result with
      |none=>⟨(0,[]),check.gates+target.gates+found.gates⟩
      |some i=>
        let y:=(kids i).read (s.branch i)
        ⟨y.result,check.gates+target.gates+found.gates+y.gates⟩
  work:=6*bufferWord n cap+cap*(2*v+2*indexBits W+1)+ix.work+d*(3*ix.width)+univ.sup (fun i=>(kids i).work)
  scratch:=12*bufferWord n cap+4+ix.scratch+(d+1)*(8*ix.width+8)+(cap+1)*(2*v+2*indexBits W+1)+univ.sup (fun i=>(kids i).scratch)
  correct:=by
    intro xs room s hs
    let fam:=fun i=>(cs i).core
    have live:s∈(bankRead fam N cap xs).support:=hs
    obtain ⟨count,buf⟩:=bank_shape fam N cap xs s live
    have small:s.count≤n*n:=count ▸ room
    have ⟨test,cost⟩:=fits_buffer n cap s.count small
    by_cases cond:s.count≤cap
    · simp only [test,decide_eq_true cond,↓reduceIte,bankSource,if_pos cond,cost,true_and]
      have nbuf:s.buf.length≤cap:=buf ▸ List.length_take_le ..
      have mul:=Nat.mul_le_mul_right (2*v+2*indexBits W+1) nbuf
      omega
    · let j:=pick s.count
      obtain ⟨value,price⟩:=ix.correct s.count small
      obtain ⟨slot,lookup⟩:=read_index_slot ix.room (ix.eval s.count).result j value
      have proj:(bankRead fam N cap xs).map (fun z=>z.branch j)=(fam j).read (fam j).start (xs.take (N j)):=
        (bank_coordinate fam N cap xs j (fun _ _ y=>PMF.pure y)).trans (PMF.bind_pure _)
      have branch:s.branch j∈((fam j).read (fam j).start (xs.take (N j))).support:=
        proj ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨s,live,rfl⟩
      have leaf:=(kids j).correct _ ((List.length_take_le' ..).trans room) (s.branch j) branch
      have bcost: (kids j).work≤univ.sup (fun i=>(kids i).work):=le_sup (f:=fun i=>(kids i).work) (mem_univ j)
      simp only [test,decide_eq_false cond,Bool.false_eq_true,↓reduceIte,slot,bankSource,if_neg cond,cost]
      exact ⟨leaf.1,by have h:=leaf.2;omega⟩

end MatchingPTAS.WeightBlocks

/- WeightRouterSourceWorkspace -/

/-! The contents of the actual temporary source-reader registers.
Each component is a list of elementary gate outputs, word bits, or
retained record fields. At a bank, only the chosen child is opened. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial Resources.Serial.ProbeWires UnknownLength Finset
variable {n:ℕ}
set_option allowUnsafeReducibility true in
attribute [local reducible] polyBank

private theorem const_sum {α} (xs:List α) (x:ℕ) : (xs.map (fun _=>x)).sum=xs.length*x:=by
  induction xs with
  |nil=>simp
  |cons y ys ih=>simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul];omega


structure IndexTrace {d:ℕ} {pick:ℕ→Fin d} (ix:IndexReader n pick) where
  bits:ℕ→List Bool
  bound:∀m≤n*n,(bits m).length≤ ix.scratch

structure JobTrace {A:Labeled n} {D:ChildArrayDecoder A} {W:ℕ} {r:ReturnSource D W} (j:JobReader r) where
  bits:A.core.State→List Bool
  bound:∀xs:List (Record n),xs.length≤n*n → ∀s∈(A.core.read A.core.start xs).support,(bits s).length≤j.scratch

def recordLayout (v B:ℕ) (x:Record n) :=
  [true]++highBits (fromNat v x.edge.lo.val)++highBits (fromNat v x.edge.hi.val)++
    highBits (fromNat B x.weight.num.natAbs)++highBits (fromNat B x.weight.den)

theorem record_layout (v B:ℕ) (xs:List (Record n)) :
    (xs.flatMap (recordLayout v B)).length=xs.length*(2*v+2*B+1):=by
  induction xs with
  |nil=>simp
  |cons x xs ih=>simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
                 dsimp [recordLayout];simp only [List.length_append,high_length,List.length_singleton];omega

def frameLayout {k cap d:ℕ} (v W:ℕ) (f:Frame n k cap d) :=
  let rows:=fun i:Fin k=>f.boxes[i.val].rows
  let heads:=(List.finRange k).flatMap (fun i=>true::highBits (fromNat (indexBits (k+cap+1)) (rows i).length))
  heads++((List.finRange k).flatMap rows).flatMap (recordLayout v (indexBits W))

def emptyTrace (W:ℕ):JobTrace (emptyJob (n:=n) W) where
  bits:=fun _=>[]
  bound:=by simp

def frameTrace {k cap d c} (v:ℕ) (code:CopyCode n k cap d) (guard:Frame n k cap d→Bool)
    (colors:CoinPlan (Vector (Finset (Fin n)) d) c) (ss:List (Resources.Window k×Resources.Request)) (N t W:ℕ)
    (units:code.units=inputUnits) (weight:code.weightBound=W) :
    JobTrace (frameJob v code guard colors ss N t W units weight) where
  bits:=fun s=>s.2.elim [] (frameLayout v W)
  bound:=by
    intro xs room s live
    let r:=fairSource code guard colors ss N t W units weight
    have size:=(r.limits xs s live).1
    cases hf:s.2 with
    |none=>exact Nat.zero_le _
    |some f=>
      have len:(retained (fun i:Fin k=>f.boxes[i.val])).length≤k*cap:=by
        simpa only [r,fairSource,hf,Option.elim_some] using size
      change (frameLayout v W f).length≤(k+1)*(indexBits (k+cap+1)+1)+(k*cap+1)*(2*v+2*indexBits W+1)
      dsimp [frameLayout];rw [List.length_append,record_layout,List.length_flatMap]
      simp only [List.length_cons,high_length,const_sum,List.length_finRange]
      have cnt:=Nat.mul_le_mul_right (2*v+2*indexBits W+1) len
      change _+(retained (fun i:Fin k=>f.boxes[i.val])).length*(2*v+2*indexBits W+1)≤_
      nlinarith only [cnt,Nat.zero_le (indexBits (k+cap+1)),Nat.zero_le v,Nat.zero_le (indexBits W)]

def singletonTrace (n:ℕ):IndexTrace (singletonIndex n) where
  bits:=fun _=>[false]
  bound:=by intros;exact le_rfl

def bufferTrace (n cap m:ℕ) :=
  let w:=bufferWord n cap
  let c:=fromNat w cap
  let t:=fromNat w m
  highBits c++highBits t++flip t++add c (complement t).result true++[(difference c t).result.2]

theorem buffer_trace (n cap t:ℕ) :(bufferTrace n cap t).length≤12*bufferWord n cap+4:=by
  let w:=bufferWord n cap
  have f:=difference_spec (fromNat w cap) (fromNat w t)
  dsimp only [bufferTrace]
  simp only [List.length_append,high_length,flip_len,add_len,List.length_singleton]
  change w+w+(complement _).gates+(plus _ _ _).gates+1≤12*w+4
  have price:=f.2.2
  change (complement (fromNat w t)).gates+(plus (fromNat w cap) (complement (fromNat w t)).result true).gates=6*w at price
  dsimp only [w] at price ⊢
  omega

def slotTrace {d w:ℕ} (q:Word w) :=
  let fields:=(List.finRange d).flatMap (fun i=>highBits (fromNat w i.val))
  fields++highBits q++seekKey q (fun i:Fin d=>fromNat w i.val) (List.finRange d)

theorem slot_trace (d w:ℕ) (q:Word w) :(slotTrace (d:=d) q).length≤(d+1)*(8*w+8):=by
  have search:=seekKey_len q (fun i:Fin d=>fromNat w i.val) (List.finRange d) 0
  have limit:=(find_spec q (fun i:Fin d=>fromNat w i.val) (List.finRange d) 0).2
  rw [Nat.zero_add] at search limit;rw [List.length_finRange] at limit
  dsimp only [slotTrace]
  simp only [List.length_append,List.length_flatMap,Function.comp_def,high_length,const_sum,List.length_finRange]
  rw [search]
  nlinarith only [limit,Nat.zero_le w,Nat.zero_le d,Nat.zero_le (d*w)]

def bankTrace {d:ℕ} (v:ℕ) (cs:Fin d→Labeled n) (N:Fin d→ℕ) (pick:ℕ→Fin d) (cap L W:ℕ)
    (D:∀i,ChildArrayDecoder (cs i)) (source:∀i,ReturnSource (D i) W) (kids:∀i,JobReader (source i))
    (ix:IndexReader n pick) (sx:IndexTrace ix) (sk:∀i,JobTrace (kids i)) :
    JobTrace (bankJob v cs N pick cap L W D source kids ix) where
  bits:=fun s=>
    let fit:=bufferTrace n cap s.count
    if (fitsBuffer n cap s.count).result then fit++s.buf.flatMap (recordLayout v (indexBits W)) else
      let addr:=(ix.eval s.count).result
      let visit:=(readIndexSlot (d:=d) addr).result
      fit++sx.bits s.count++slotTrace (d:=d) addr++visit.elim [] (fun i=>(sk i).bits (s.branch i))
  bound:=by
    intro xs room s hs
    let fam:=fun i=>(cs i).core
    have live:s∈(bankRead fam N cap xs).support:=hs
    obtain ⟨ct,buf⟩:=bank_shape fam N cap xs s live
    have sm:s.count≤n*n:=ct ▸ room
    have threshold:=buffer_trace n cap s.count
    have ceiling:(bankJob v cs N pick cap L W D source kids ix).scratch=12*bufferWord n cap+4+ix.scratch+
        (d+1)*(8*ix.width+8)+(cap+1)*(2*v+2*indexBits W+1)+univ.sup (fun i=>(kids i).scratch):=rfl
    rw [ceiling]
    split
    · rw [List.length_append,record_layout]
      have lim: s.buf.length≤cap:=buf ▸ List.length_take_le ..
      have bound:=Nat.mul_le_mul_right (2*v+2*indexBits W+1) (lim.trans (Nat.le_succ _))
      change s.buf.length*(2*v+2*indexBits W+1)≤(cap+1)*(2*v+2*indexBits W+1) at bound
      omega
    · let j:=pick s.count
      have coord:(bankRead fam N cap xs).map (fun t=>t.branch j)=(fam j).read (fam j).start (xs.take (N j)):=
        (bank_coordinate fam N cap xs j (fun _ _ y=>PMF.pure y)).trans (PMF.bind_pure _)
      have leaf:s.branch j∈((fam j).read (fam j).start (xs.take (N j))).support:=
        coord ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨s,live,rfl⟩
      have intra:=(sk j).bound _ ((List.length_take_le' ..).trans room) _ leaf
      have fits: (kids j).scratch≤univ.sup (fun i=>(kids i).scratch):=le_sup (f:=fun i=>(kids i).scratch) (mem_univ j)
      have dst:=(read_index_slot ix.room (ix.eval s.count).result j (ix.correct s.count sm).1).1
      dsimp only
      rw [dst];simp only [Option.elim_some,List.length_append]
      have a:=sx.bound s.count sm
      have b:=slot_trace d ix.width (ix.eval s.count).result
      omega

end MatchingPTAS.WeightBlocks

/- WeightRouterFairJobs -/

/-! Uniformly bounded physical source readers through both the unknown
horizon bank and the known-prefix buffered/fair disjunction. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial UnknownLength Finset
variable {n:ℕ}

def sourceWork (n v W cap d ix iw leaf:ℕ) :=6*bufferWord n cap+cap*(2*v+2*indexBits W+1)+iw+d*(3*ix)+leaf
def sourceSpace (n v W cap d ix isp leaf:ℕ) :=12*bufferWord n cap+4+isp+(d+1)*(8*ix+8)+
  (cap+1)*(2*v+2*indexBits W+1)+leaf
def leafWork (v W k cap:ℕ) :=k+k*cap*(2*v+2*indexBits W+1)
def leafSpace (v W k cap:ℕ) :=(k+1)*(indexBits (k+cap+1)+1)+(k*cap+1)*(2*v+2*indexBits W+1)

structure ReadyJob {A:Labeled n} (D:ChildArrayDecoder A) (W m R fee peak:ℕ) where
  src:ReturnSource D W
  reader:JobReader src
  workspace:JobTrace reader
  rows:src.rowsLimit≤m
  radius:src.radiusLimit≤R
  work:reader.work≤fee
  space:reader.scratch≤peak

def ReadyJob.widen {A:Labeled n} {D:ChildArrayDecoder A} {W m R w p m' R' w' p':ℕ}
    (x:ReadyJob D W m R w p) (ms:m≤m') (Rs:R≤R') (ws:w≤w') (ps:p≤p') :ReadyJob D W m' R' w' p' :=
  ⟨x.src,x.reader,x.workspace,x.rows.trans ms,x.radius.trans Rs,x.work.trans ws,x.space.trans ps⟩

def readyBank {d:ℕ} (v:ℕ) (cs:Fin d→Labeled n) (N:Fin d→ℕ) (pick:ℕ→Fin d) (cap L W m R wf sp:ℕ)
    (D:∀i,ChildArrayDecoder (cs i)) (k:∀i,ReadyJob (D i) W m R wf sp) (ix:IndexReader n pick) (trace:IndexTrace ix) :
    ReadyJob (bankRows cs N pick cap L W D) W (max cap m) (max L R)
      (sourceWork n v W cap d ix.width ix.work wf) (sourceSpace n v W cap d ix.width ix.scratch sp) where
  src:=bankSource cs N pick cap L W D (fun i=>(k i).src)
  reader:=bankJob v cs N pick cap L W D (fun i=>(k i).src) (fun i=>(k i).reader) ix
  workspace:=bankTrace v cs N pick cap L W D (fun i=>(k i).src) (fun i=>(k i).reader) ix trace (fun i=>(k i).workspace)
  rows:=max_le_max_left cap (Finset.sup_le (fun i _=>(k i).rows))
  radius:=max_le_max_left L (Finset.sup_le (fun i _=>(k i).radius))
  work:=Nat.add_le_add_left (Finset.sup_le (fun i _=>(k i).work)) _
  space:=Nat.add_le_add_left (Finset.sup_le (fun i _=>(k i).space)) _

def readyEmpty (W:ℕ):ReadyJob (archiveRows (fun (_:Bank n 0 0) _ _=>false) (fun _=>1) 0 0) W 0 0 0 1 :=
  ⟨emptySource W,emptyJob W,emptyTrace W,le_rfl,le_rfl,le_rfl,le_rfl⟩

def shortWork (n v W cap:ℕ) :=sourceWork n v W cap 1 1 0 0
def shortSpace (n v W cap:ℕ) :=sourceSpace n v W cap 1 1 1 1

private def castReady {A A':Labeled n} (same:A=A') {D:ChildArrayDecoder A} {D':ChildArrayDecoder A'}
    (dec:HEq D D') {W m R w p:ℕ} (job:ReadyJob D W m R w p) : ReadyJob D' W m R w p:=by
  cases same;cases dec;exact job

private theorem cast_ready_view {α β:Type} (h:α=β) (y:β):HEq (h.mpr y) y:=by cases h;rfl

def readyHorizon (v N threshold L W m R fee peak:ℕ) (big:ℕ→Labeled n) (D:∀j,ChildArrayDecoder (big j))
    (k:∀j,ReadyJob (D j) W m R fee peak) :
    ReadyJob (horizonRows threshold L W big N D) W (max (2*n*threshold) m) (max L R)
      (max (shortWork n v W (2*n*threshold)) fee) (max (shortSpace n v W (2*n*threshold)) peak):=by
  by_cases small:N≤2*n*threshold
  · have choice:N.decLe (2*n*threshold)=isTrue small:=Subsingleton.elim _ _
    simp only [horizonRows,byHorizon,choice,id_eq]
    let cs:=fun _:Fin 1=>labeledArchive (n:=n) (k:=0) (cap:=0) (fun _ _ _=>false) (fun _=>1) 0 0
    let ds:=fun _:Fin 1=>archiveRows (fun (_:Bank n 0 0) _ _=>false) (fun _=>1) 0 0
    let q:=readyBank v cs (fun _=>0) (fun _=>0) (2*n*threshold) L W 0 0 0 1
      ds (fun _=>readyEmpty W) (singletonIndex n) (singletonTrace n)
    refine castReady (A:=bufferedBranch n (2*n*threshold) L W) (A':=byHorizon n threshold L W big N)
      (by simp [byHorizon,small]) (D:=bankRows cs (fun _=>0) (fun _=>0) (2*n*threshold) L W ds) ?_
      (q.widen (max_le (le_max_left ..) (Nat.zero_le _)) (max_le (le_max_left ..) (Nat.zero_le _))
        (le_max_left ..) (le_max_left ..))
    exact (cast_ready_view _ _).symm
  · have choice:N.decLe (2*n*threshold)=isFalse small:=Subsingleton.elim _ _
    simp only [horizonRows,byHorizon,choice,id_eq]
    refine castReady (A:=big (min N (n*n))) (A':=byHorizon n threshold L W big N)
      (by simp [byHorizon,small]) ?_ ((k _).widen (le_max_right ..) (le_max_right ..) (le_max_right ..) (le_max_right ..))
    simp only [horizonRows,byHorizon,choice,id_eq];exact (cast_ready_view _ _).symm

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open WeightBlocks Resources UnknownLength Finset

def fairJobs {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold s e retries v:ℕ) :
    let W:=b^b
    let a:=t.program I n scoreDen
    let cap:=2*n*(W*b*level b n h)
    let f:=1+1/(b:ℝ)/(W:ℝ)
    ∀hf:1<f,∀ix:IndexReader n (selectedIndex n f hf),IndexTrace ix →
    ReadyJob (fairEOFDecoder t hb I n h Q threshold s e retries) W
      (max cap (max (2*n*threshold) (a.K*t.capacity I n))) (max e (max s a.decoderRadius))
      (sourceWork n v W cap (bankSize n f) ix.width ix.work (max (shortWork n v W (2*n*threshold)) (leafWork v W a.K (t.capacity I n))))
      (sourceSpace n v W cap (bankSize n f) ix.width ix.scratch (max (shortSpace n v W (2*n*threshold)) (leafSpace v W a.K (t.capacity I n)))):=by
  intro W a cap f hf ix trace
  apply readyBank (ix:=ix) (trace:=trace)
  intro i
  apply readyHorizon
  intro j
  exact ⟨fairSource _ _ _ _ _ _ _ rfl rfl,frameJob v _ _ _ _ _ _ _ rfl rfl,frameTrace v _ _ _ _ _ _ _ rfl rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

end MatchingPTAS.CausalCall

/- WeightRouterJobEnvelopes -/

/-! The time and temporary space needed just to locate and materialize
the selected child are bounded by n times a fixed polynomial in the
public logarithmic parameters. The original rational precision plays
no role in a bounded-integer child source. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength Finset

def selectionEnvelope (x:ℕ) :=
  let q:=2*x+2*x+1
  (12*(4*x+2)+5)+(x+1)*(8*x+8)+(x+1)*q+x*(3*x)+2*x+2

def frameEnvelope (x:ℕ) :=
  (x+1)*(2*x+4)+(x*x+1)*(4*x+1)+x+x*x*(4*x+1)

private theorem buffer_word_le {n Λ x cap:ℕ} (hn:0<n) (square:n*n<2^(3*Λ)) (lv:Λ≤x) (c:cap≤n*x) :
    bufferWord n cap≤n*(4*x+2):=by
  dsimp [bufferWord,indexBits]
  by_cases lt:cap≤n*n
  · rw [max_eq_right lt]
    have bound:= (Nat.log_lt_iff_lt_pow (b:=2) (by decide) (Nat.ne_of_gt (Nat.mul_pos hn hn))).mpr square
    have scale:=Nat.mul_le_mul_right (4*x+2) (show 1≤n from hn)
    nlinarith only [bound,lv,scale]
  · rw [max_eq_left (by omega)]
    have log:=Nat.log_le_self 2 cap
    nlinarith only [log,c,hn,Nat.zero_le (n*x)]

theorem bounded_bank_reader {n Λ x v W cap d ix iw isp leafTime leafSpace F:ℕ}
    (hn:0<n) (square:n*n<2^(3*Λ)) (lv:Λ≤x) (pos:1≤x)
    (vert:v≤x) (weight:indexBits W≤x) (rows:cap≤n*x) (count:d≤x) (address:ix≤x)
    (time:iw≤x) (space:isp≤x) (a:leafTime≤n*F) (z:leafSpace≤n*F) :
    sourceWork n v W cap d ix iw leafTime≤n*(selectionEnvelope x+F) ∧
    sourceSpace n v W cap d ix isp leafSpace≤n*(selectionEnvelope x+F):=by
  let q:=2*x+2*x+1
  have tick:bufferWord n cap≤n*(4*x+2):=buffer_word_le hn square lv rows
  have k:2*v+2*indexBits W+1≤q:=by dsimp [q];omega
  have scale (u:ℕ):u≤n*u:=by simpa using Nat.mul_le_mul_right u (show 1≤n from hn)
  have du:d≤n*x:=count.trans (scale _)
  have d1:d+1≤n*(x+1):=by have h:=scale (x+1);omega
  have r1:cap+1≤n*(x+1):=by rw [Nat.mul_add,Nat.mul_one];omega
  have ct:=Nat.mul_le_mul rows k
  have ct':=Nat.mul_le_mul r1 k
  have step:=Nat.mul_le_mul du (Nat.mul_le_mul_left 3 address)
  have sel:=Nat.mul_le_mul d1 (show 8*ix+8≤8*x+8 by omega)
  have per:=Nat.mul_le_mul_left 12 tick
  have fee:=Nat.mul_le_mul_left 6 tick
  have tw:=time.trans (scale x)
  have sp:=space.trans (scale x)
  dsimp [sourceWork,sourceSpace,selectionEnvelope,q] at *
  constructor
  · nlinarith only [fee,ct,tw,step,a,hn, Nat.zero_le (n*x*x),Nat.zero_le (n*x),Nat.zero_le (n*F)]
  · nlinarith only [per,sel,ct',sp,z,hn,Nat.zero_le (n*x*x),Nat.zero_le (n*x)]

theorem bounded_frame_reader {n cap k x v W:ℕ} (hn:0<n) (count:k≤x) (rc:cap≤n*x) (name:v≤x) (iw:indexBits W≤x) :
    leafWork v W k cap≤n*frameEnvelope x ∧ leafSpace v W k cap≤n*frameEnvelope x:=by
  have scale (u:ℕ):u≤n*u:=by simpa using Nat.mul_le_mul_right u (show 1≤n from hn)
  have code:indexBits (k+cap+1)+1≤n*(2*x+4):=by
    dsimp [indexBits];have log:=Nat.log_le_self 2 (k+cap+1);have v:=count.trans (scale x)
    nlinarith only [log,rc,v,hn]
  have sz:k*cap≤x*(n*x):=Nat.mul_le_mul count rc
  have old:k*cap+1≤n*(x*x+1):=by nlinarith only [sz,hn]
  have wd:2*v+2*indexBits W+1≤4*x+1:=by omega
  have one:=Nat.mul_le_mul (Nat.succ_le_succ count) code
  have two:=Nat.mul_le_mul old wd
  have three:=Nat.mul_le_mul sz wd
  have kk:=count.trans (scale x)
  dsimp [leafWork,leafSpace,frameEnvelope]
  constructor <;> nlinarith only [one,two,three,kk,hn,Nat.zero_le (n*x*x*x),Nat.zero_le (n*x*x),Nat.zero_le (n*x)]

end MatchingPTAS.WeightBlocks
