import MatchingPTAS.WeightRouterTrueAssembly

/-! A state-only end-of-stream computation. Its numerical inputs are
the ordered child states and retained original records. The arrays
produced by the child searches feed the sort, greedy matching and
original-weight comparison directly. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial Resources.Serial.ProbeWires UnknownLength Finset WeightSparseBank
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

structure JobReader {W:ℕ} (r:ReturnSource D W) where
  read : A.core.State→WithGates (ℕ×List (Record n))
  work : ℕ
  scratch : ℕ
  correct : ∀xs:List (Record n),xs.length≤n*n → ∀s∈(A.core.read A.core.start xs).support,
    (read s).result=(r.radius s,r.rows s) ∧ (read s).gates≤work

def readReport (r:ReturnSource D (b^b)) (reader:JobReader r) (ids:n≤2^v)
    (s:OrderedDirectory b A.core.State) (k:Key b) :=
  let found:=lookupKey k s.rows
  match found.result with
  |none=>(⟨(k,[]),found.gates⟩:WithGates (Key b×List (Record n)))
  |some y=>
    let src:=reader.read y
    let ans:=arrayReturn ids (b^b) src.result.1 src.result.2
    ⟨(k,ans.result),found.gates+src.gates+ans.gates⟩

def readReports (r:ReturnSource D (b^b)) (reader:JobReader r) (ids:n≤2^v)
    (s:OrderedDirectory b A.core.State) :=
  let rows:=s.keys.attach.map (fun k=>readReport r reader ids s k.val)
  (⟨rows.map WithGates.result,(rows.map WithGates.gates).sum⟩:WithGates (List (Key b×List (Record n))))

def rawPreparation (ids:n≤2^v) (table:List (Key b×List (Record n))) :=
  let keys:=table.map Prod.fst
  let collect:=fun i:Fin b=>
    let order:=keyOrder keys i
    let hits:=order.result.map (fun k=>lookupKey k table)
    let tagged:=order.result.flatMap (fun k=>keyTags k ((lookupKey k table).result.getD []))
    let matchRows:=greedyScan ids (tagged.map Prod.fst)
    (⟨matchRows.result,order.gates+((hits.map WithGates.gates).sum+matchRows.gates)⟩:WithGates (List (Edge n)))
  let outputs:=(univ:Finset (Fin b)).toList.map collect
  (⟨[]::outputs.map WithGates.result,(keys.map (fun k=>(lookupKey k table).gates)).sum+(outputs.map WithGates.gates).sum⟩:
    WithGates (List (List (Edge n))))

theorem raw_preparation {u:Packet b n} (ids:n≤2^v) (a:ReportArrays u) :
    (rawPreparation ids a.table).result=a.candidateRows ids ∧ (rawPreparation ids a.table).gates=a.preparationCost ids:=by
  dsimp [rawPreparation,ReportArrays.candidateRows,ReportArrays.preparationCost,ReportArrays.tags,ReportArrays.keys,
    ReportArrays.children,sortKeys]
  simp only [List.map_map,Function.comp_def] <;> constructor <;> first | rfl | trivial

def rawOriginalScore (ids:n≤2^v) (rows:List (Record n)) (candidates:List (List (Edge n))) :=
  let precision:=savedPrecision rows
  let score:=ReportArrays.trueScore ids rows (val precision.result.word)
  let champ:=candidates.reverse.foldl (visitCandidate score) ⟨none,0⟩
  (⟨champ.result,precision.gates+champ.gates⟩:WithGates (Option (List (Edge n))))

def reportReadBound (b n B selector:ℕ) :=
  let T:=routedLimit b n
  T*(T*(3*b+3*(B+2*b+2)+5)+selector)

def listScratchBits (n v W R m:ℕ) :=
  let u:=indexBits (R^2*W)
  localMemory n (indexBits W) R m v u+localCursorWork R+vertexAddressWork n v R+
    m*(6*v)+(R*(3*v)+R^2*(6*v)+3)+6*(2*v+1)*(n+m+R^2+1)

def finishBits (b B n v R m table S:ℕ) :=ReportArrays.rawBits n b v+ReportArrays.outerBitsLimit b B n 0 v+
  listScratchBits n v (b^b) R m+attributeStored v B table+32*(1+n*(B+2))+64+S

def physicalFinish (r:ReturnSource D (b^b)) (reader:JobReader r) (ids:n≤2^v) (B:ℕ)
    (z:OrderedDirectory b A.core.State × List (Record n)) :MeteredChild (Finset (Edge n)) :=
  let src:=readReports r reader ids z.1
  let prep:=rawPreparation ids src.result
  let final:=rawOriginalScore ids z.2 prep.result
  let out:=(final.result.getD []).toFinset
  let move:=ReportArrays.trafficBound b n*ReportArrays.transferWidth b B n v+trueTableTraffic b n B v z.2.length
  ⟨out,(v+v+1)*n,src.gates+prep.gates+final.gates+move,
    finishBits b B n v r.radiusLimit r.rowsLimit z.2.length reader.scratch⟩

private theorem sum_surcharge {α:Type} (xs:List α) (f g:α→ℕ) (c:ℕ) (per:∀x∈xs,f x≤c+g x) :
    (xs.map f).sum≤xs.length*c+(xs.map g).sum:=by
  induction xs with
  |nil=>simp
  |cons x xs ih=>
    have a:=per x List.mem_cons_self
    have b:=ih (fun y h=>per y (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega

theorem read_reports (r:ReturnSource D (b^b)) (reader:JobReader r) (ids:n≤2^v)
    (s:OrderedDirectory b A.core.State) (xs:List (Record n)) (room:xs.length≤n*n)
    (seen:s.erase∈(run (rules n b) A.core.start (step A) xs).support) (B:ℕ)
    (key:∀k∈s.keys,keyWidth k≤B+2*b+2) (len:s.keys.length≤routedLimit b n) :
    let p:=readReports r reader ids s
    p.result=actualTables r ids s ∧ p.gates≤reportReadBound b n B reader.work+actualChildWork r ids s:=by
  intro p
  let runJob:=fun i:{k//k∈s.keys}=>(i.val,r.radius (s.states ⟨i.val,List.mem_toFinset.mpr i.property⟩),
    r.rows (s.states ⟨i.val,List.mem_toFinset.mpr i.property⟩))
  let K:=routedLimit b n*((3*b+3*(B+2*b+2)+5))
  have keys:s.rows.map Prod.fst=s.keys:=materialize_keys ..
  have allKeys (q)(hq:q∈s.rows):keyWidth q.1≤B+2*b+2:=key q.1 (keys ▸ List.mem_map.mpr ⟨q,hq,rfl⟩)
  have count:s.rows.length≤routedLimit b n:=(List.length_map (as:=s.rows) Prod.fst) ▸ (keys ▸ len)
  have one (i:{k//k∈s.keys}) :
      let x:=readReport r reader ids s i.val
      let a:=arrayReport ids (b^b) (runJob i)
      x.result=(i.val,a.result) ∧ x.gates≤(K+reader.work)+a.gates:=by
    intro x a
    let st:=s.states ⟨i.val,List.mem_toFinset.mpr i.property⟩
    have found:(lookupKey i.val s.rows).result=some st:=by
      rw [lookupKey_eq];exact (materialize_lookup s.erase s.keys rfl i.val).trans (dif_pos (List.mem_toFinset.mpr i.property))
    have state:=stored_key_input A xs s.erase seen s.keys rfl i.val st found
    obtain ⟨sr,sc⟩:=reader.correct (keyInput i.val xs) ((List.length_map ..).le.trans ((List.length_filter_le ..).trans room)) st state
    have cg: (lookupKey i.val s.rows).gates≤K:=(lookup_key i.val s.rows (B+2*b+2) (key _ i.property) allKeys).2.trans (Nat.mul_le_mul_right _ count)
    dsimp only [x,readReport];rw [found];dsimp only;rw [sr]
    exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add cg sc) _⟩
  constructor
  · dsimp only [p,readReports,actualTables,returnJobs]
    simp only [List.map_map,Function.comp_def];apply List.map_congr_left
    intro i _;exact (one i).1
  · dsimp only [p,readReports,actualChildWork,returnJobs]
    simp only [List.map_map,Function.comp_def]
    apply (sum_surcharge s.keys.attach (fun i=>(readReport r reader ids s i.val).gates)
      (fun i=>(arrayReport ids (b^b) (runJob i)).gates) (K+reader.work) (fun i _=>(one i).2)).trans
    apply Nat.add_le_add_right
    rw [List.length_attach];exact Nat.mul_le_mul_right _ len

def finishWorkLimit (b n B v R m T lookup:ℕ) :=
  reportReadBound b n B lookup+routedLimit b n*arrayReturnWork n (b^b) v R m+
    ReportArrays.outerWorkLimit b B n v+trueComparisonWork b n B v T+trueTableTraffic b n B v T+
    ReportArrays.trafficBound b n*ReportArrays.transferWidth b B n v

set_option allowUnsafeReducibility true in
attribute [local reducible] orderedMachine originalRun keepOriginal OrderedDirectory.erase

theorem finish_on_run (hb:1<b) (hn:0<n) (r:ResidentPlan D) (f:ReturnSource D (b^b)) (reader:JobReader f)
    (ids:n≤2^v) (G:GraphInput n) (B:ℕ) (fit:∀x∈G.records,recordBound B x) (resident:A.core.State→ℕ)
    (init:PMF (MeteredChild A.core.State)) (adv:A.core.State→Record n→PMF (MeteredChild A.core.State))
    (S W P:ℕ) (child:RoutedChild (b:=b) A resident init adv S W P) (valid:AlwaysMatching A)
    (xs:List (Record n)) (ord:xs∈G.uniformOrder.support) :
    let m:=routedLimit b n*r.limit
    let run:=originalRun hb r ids B S resident init adv xs
    ∀z∈run.support,let out:=physicalFinish f reader ids B z.value
    out.value=originalReturn D ids z ∧
    out.work≤finishWorkLimit b n B v f.radiusLimit f.rowsLimit m reader.work ∧
    out.peak≤finishBits b B n v f.radiusLimit f.rowsLimit m reader.scratch ∧
    out.stored=(2*v+1)*n := by
  intro m run z hz out
  have perm:xs.Perm G.records.toList:=(G.uniformOrder_support xs).mp ord
  have source (x)(hx:x∈xs):x∈G.records:=mem_toList.mp (perm.mem_iff.mp hx)
  have room:xs.length≤n*n:=perm.length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  let y:=z.value.1
  let a:=storedArrays D y.erase y.keys
  have joint:eraseOriginal z.value∈((keepOriginal (machine b hb A) (residentKeys r) (storedPacket D)).read
      (keepOriginal (machine b hb A) (residentKeys r) (storedPacket D)).start xs).support:=by
    rw [←(original_run hb hn r ids G B fit resident init adv S W P child xs source room).2.1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  have live:y.erase∈(WeightSparseBank.run (rules n b) A.core.start (step A) xs).support:=by
    change y.erase∈((machine b hb A).read (machine b hb A).start xs).support
    rw [←keep_original_projects (machine b hb A) (residentKeys r) (storedPacket D) xs]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨eraseOriginal z.value,joint,rfl⟩
  have packet:storedPacket D y.erase∈(packets G b A).support:=by
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨xs,ord,(PMF.mem_support_bind_iff _ _ _).mpr ⟨y.erase,live,?_⟩⟩
    rw [report_of_rows D];simp
  have count:y.keys.length≤routedLimit b n:=by
    have eq:=shape_law (rules n b) A.core.start (step A) xs y.erase live
    have bound:y.erase.layout.keys.card≤routedLimit b n:=eq ▸ prefix_count hn hb xs
    exact (List.toFinset_card_of_nodup y.once) ▸ bound
  have widths (k)(hk:k∈y.keys):keyWidth k≤B+2*b+2:=a.actual_key_width hb B G fit A packet k
    ((a.key_mem k).mpr (List.mem_toFinset.mpr hk))
  obtain ⟨read,cash⟩:=read_reports f reader ids y xs room live B widths count
  obtain ⟨table,job⟩:=actual_tables f ids hb hn G xs source y live
  have st:(readReports f reader ids y).result=a.table:=read.trans table
  have cal:=raw_preparation ids a
  have cap:=(original_completion hb hn r ids G B fit resident init adv S W P child valid xs ord).2 z hz
  obtain ⟨_,ls,_,_,cost⟩:=cap
  have sizeTable:tableTraffic ids a B z.value.2=trueTableTraffic b n B v z.value.2.length:=by
    dsimp only [tableTraffic,trueTableTraffic];rw [show (a.candidateRows ids).length=b+1 by simp [ReportArrays.candidateRows]]
  change trueBuildWork ids a B+(a.trueResult ids z.value.2).gates+tableTraffic ids a B z.value.2≤
    ReportArrays.outerWorkLimit b B n v+trueComparisonWork b n B v m+trueTableTraffic b n B v m at cost
  rw [sizeTable] at cost
  have total: (readReports f reader ids y).gates≤reportReadBound b n B reader.work+
      routedLimit b n*arrayReturnWork n (b^b) v f.radiusLimit f.rowsLimit:=cash.trans (Nat.add_le_add_left job _)
  have raw:(rawOriginalScore ids z.value.2 (a.candidateRows ids))=a.trueResult ids z.value.2:=rfl
  change _ ∧ _ ∧ _ ∧ _
  dsimp only [out,physicalFinish]
  rw [show (readReports f reader ids z.value.1).result=a.table from st,cal.1,cal.2,raw]
  refine ⟨rfl,?_,?_,by ring⟩
  · dsimp only [trueBuildWork] at cost
    dsimp only [finishWorkLimit,m,y,a] at *
    omega
  · dsimp [finishBits,attributeStored];gcongr

end MatchingPTAS.WeightBlocks
