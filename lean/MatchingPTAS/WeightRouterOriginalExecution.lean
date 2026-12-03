import MatchingPTAS.WeightBilledStream
import MatchingPTAS.WeightRouterResidentKeys
import MatchingPTAS.WeightOriginalStream
import MatchingPTAS.WeightRouterAttributeStep
import MatchingPTAS.WeightRouterTrueRun
import MatchingPTAS.WeightRouterEOFJoint

/- WeightRouterOriginalPath -/

/-! Retain the actual key order and the original weight table on a common
trajectory. Erasing only the key order gives the joint distribution of
the abstract router and its retained table after every input prefix. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources WeightSparseBank
variable {n b:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

abbrev orderedOriginal (hb:1<b) (r:ResidentPlan D) (resident:A.core.State→ℕ)
    (initial:PMF (MeteredChild A.core.State))
    (advance:A.core.State→Record n→PMF (MeteredChild A.core.State)) :=
  keepOriginal (orderedMachine hb A resident initial advance)
    (fun z=>residentKeys r z.erase) (fun z=>storedPacket D z.erase)

abbrev eraseOriginal (z:OrderedDirectory b A.core.State × List (Record n)) :=(z.1.erase,z.2)

theorem ordered_original_step (hb:1<b) (G:GraphInput n) (resident:A.core.State→ℕ)
    (initial:PMF (MeteredChild A.core.State)) (advance:A.core.State→Record n→PMF (MeteredChild A.core.State))
    (S W P:ℕ) (child:RoutedChild (b:=b) A resident initial advance S W P)
    (ys:List (Record n)) (given:∀y∈ys,y∈G.records) (count:ys.length<n*n)
    (s:OrderedDirectory b A.core.State) (seen:s∈((orderedMachine hb A resident initial advance).read
      (orderedMachine hb A resident initial advance).start ys).support) (x:Record n) (hx:x∈G.records) :
    ((orderedMachine hb A resident initial advance).step s x).map OrderedDirectory.erase=(machine b hb A).step s.erase x := by
  let M:=orderedMachine hb A resident initial advance
  have prev:= (ordered_stream hb G A resident initial advance S W P child ys given count.le).1
  have live:s.erase∈(run (rules n b) A.core.start (step A) ys).support:=by
    rw [←prev];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,seen,rfl⟩
  change ((orderedDispatch hb A s x resident initial advance).map MeteredChild.value).map OrderedDirectory.erase=_
  rw [PMF.map_comp]
  apply ordered_dispatch_law
  intro k _
  exact (routed_child_step hb G A ys given count x hx s.erase live s.keys s.once rfl resident initial advance S W P child k).1

set_option allowUnsafeReducibility true in
attribute [local reducible] orderedMachine keepOriginal machine

theorem ordered_original_path (hb:1<b) (r:ResidentPlan D) (G:GraphInput n) (resident:A.core.State→ℕ)
    (initial:PMF (MeteredChild A.core.State)) (advance:A.core.State→Record n→PMF (MeteredChild A.core.State))
    (S W P:ℕ) (child:RoutedChild (b:=b) A resident initial advance S W P)
    (xs:List (Record n)) (source:∀x∈xs,x∈G.records) (size:xs.length≤n*n) :
    let M:=orderedOriginal hb r resident initial advance
    let Y:=keepOriginal (machine b hb A) (residentKeys r) (storedPacket D)
    (M.read M.start xs).map eraseOriginal=Y.read Y.start xs := by
  intro M Y
  let O:=orderedMachine hb A resident initial advance
  induction xs using List.reverseRecOn with
  | nil=>
    change ((PMF.pure _).map _).map _=(PMF.pure _).map _
    simp only [PMF.pure_map];rfl
  | append_singleton ys x ih=>
    have small:ys.length<n*n:=by simp only [List.length_append,List.length_singleton] at size;omega
    have prior (y)(hy:y∈ys):y∈G.records:=source y (List.mem_append_left _ hy)
    have graph:=source x (by simp)
    let p:PMF (OrderedDirectory b A.core.State × List (Record n)):=M.read M.start ys
    let pr:=keep_original_projects O (fun z=>residentKeys r z.erase) (fun z=>storedPacket D z.erase) ys
    have exactStep (s)(hs:s∈p.support) :
        (M.step s x).map eraseOriginal=Y.step (eraseOriginal s) x:=by
      have h:s.1∈(O.read O.start ys).support:=by
        rw [←pr];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩
      have eq:=ordered_original_step hb G resident initial advance S W P child ys prior small s.1 h x graph
      let add (t:State (Key b) A.core.State):=(t,carryOriginal (residentKeys r t) s.2 x)
      change (((O.step s.1 x).map _).map eraseOriginal)=((machine b hb A).step s.1.erase x).map add
      rw [←eq]
      exact (PMF.map_comp (p:=O.step s.1 x) _ eraseOriginal).trans (PMF.map_comp (p:=O.step s.1 x) OrderedDirectory.erase add).symm
    rw [M.read_append,Y.read_append,←ih prior small.le]
    change (p.bind (fun s=>M.step s x)).map eraseOriginal=(p.map eraseOriginal).bind (fun s=>Y.step s x)
    rw [PMF.map_bind,PMF.bind_map]
    exact on_support_public p _ _ exactStep

end MatchingPTAS.WeightBlocks

/- WeightRouterAttributeDispatch -/

/-! After the billed routing update the retained original records are scanned
twice. A serial implementation may read the entire next identifier array
for each record in the second scan. The work charge includes reading and
writing every such field and collecting that array from the child states. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources WeightSparseBank
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def attributeTransfers (v B nr no:ℕ) :=
  (nr+2*(no+1)*nr)*(2*v+1) + (6*(no+1)+2)*(2*v+2*B+1)

def attributeTraffic (v B m:ℕ) :=attributeTransfers v B m m
def attributeStored (v B m:ℕ) :=(2*v+2*B+1)*m

def attributed (r:ResidentPlan D) (ids:n≤2^v) (B:ℕ) (old:List (Record n))
    (x:Record n) (z:MeteredChild (OrderedDirectory b A.core.State)) :
      MeteredChild (OrderedDirectory b A.core.State × List (Record n)) :=
  let es:=residentOrder r z.value.erase z.value.keys rfl
  let label:=carryRows ids es old x
  ⟨(z.value,label.result),z.stored+attributeStored v B label.result.length,
    z.work+label.gates+attributeTransfers v B es.length old.length,
    z.peak+attributeSpace v B (max es.length old.length)⟩

def originalDispatch (hb:1<b) (r:ResidentPlan D) (ids:n≤2^v) (B S:ℕ)
    (resident:A.core.State→ℕ) (init:PMF (MeteredChild A.core.State))
    (adv:A.core.State→Record n→PMF (MeteredChild A.core.State))
    (s:OrderedDirectory b A.core.State × List (Record n)) (x:Record n) :=
  (billedDispatch hb A B S resident init adv s.1 x).map (attributed r ids B s.2 x)

theorem original_dispatch (hb:1<b) (hn:0<n) (r:ResidentPlan D) (ids:n≤2^v) (G:GraphInput n) (B:ℕ)
    (fit:∀x∈G.records,recordBound B x) (resident:A.core.State→ℕ) (init:PMF (MeteredChild A.core.State))
    (adv:A.core.State→Record n→PMF (MeteredChild A.core.State)) (S W P:ℕ)
    (child:RoutedChild (b:=b) A resident init adv S W P) (xs:List (Record n)) (given:∀x∈xs,x∈G.records)
    (room:xs.length<n*n) (x:Record n) (valid:x∈G.records) :
    let M:=orderedOriginal hb r resident init adv
    let m:=routedLimit b n*r.limit
    ∀s∈(M.read M.start xs).support,
      let next:=originalDispatch hb r ids B S resident init adv s x
      next.map MeteredChild.value=M.step s x ∧
      childLimit next (outerResident b B n S+attributeStored v B m)
        (outerArrival b B n W+attributeWork v m+attributeTraffic v B m)
        (outerPeak b B n S P+attributeSpace v B m) := by
  intro M m s hs next
  let O:=orderedMachine hb A resident init adv
  let Y:=machine b hb A
  let Z:=keepOriginal Y (residentKeys r) (storedPacket D)
  have proj:=ordered_original_path hb r G resident init adv S W P child xs given room.le
  have joint:eraseOriginal s∈(Z.read Z.start xs).support:=by
    rw [←proj];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩
  have empty (y)(hy:y∈Y.start.support):residentKeys r y=∅:=by
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hy;exact resident_keys_empty r
  obtain ⟨eq,src,unique,_⟩:=keep_original_invariant Y (residentKeys r) (storedPacket D) empty
    (resident_keys_step r) (fun t=>t∈G.records) xs given _ joint
  have alive:s.1∈(O.read O.start xs).support:=by
    rw [←keep_original_projects O (fun z=>residentKeys r z.erase) (fun z=>storedPacket D z.erase) xs]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩
  have live:s.1.erase∈(run (rules n b) A.core.start (step A) xs).support:=by
    rw [←(ordered_stream hb G A resident init adv S W P child xs given room.le).1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s.1,alive,rfl⟩
  obtain ⟨law,paid⟩:=billed_dispatch hb hn G B fit A resident init adv S W P child xs given room x valid s.1 alive
  let tick:=billedDispatch hb A B S resident init adv s.1 x
  let add:=fun z:OrderedDirectory b A.core.State=>(z,carryOriginal (residentKeys r z.erase) s.2 x)
  have same (z:MeteredChild (OrderedDirectory b A.core.State)) :
      (attributed r ids B s.2 x z).value=add z.value:=by
    refine Prod.ext rfl ?_
    change (carryRows ids _ s.2 x).result=carryOriginal (residentKeys r z.value.erase) s.2 x
    exact (carry_rows ids _ s.2 x).1.trans (congrArg (fun F=>carryOriginal F s.2 x) (resident_order r z.value.erase z.value.keys rfl))
  constructor
  · change (tick.map (attributed r ids B s.2 x)).map MeteredChild.value=(O.step s.1 x).map add
    rw [←law,PMF.map_comp,PMF.map_comp]
    exact congrArg (fun f=>tick.map f) (funext same)
  · intro y hy
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hy
    have raw:z.value∈(O.step s.1 x).support:=by
      rw [←law];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    have hp:z.value.erase∈(Y.step s.1.erase x).support:=by
      rw [←ordered_original_step hb G resident init adv S W P child xs given room s.1 alive x valid]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z.value,raw,rfl⟩
    obtain ⟨_,_,cnt,num,old,cost,_⟩:=attribute_step r hb hn ids G B fit xs s.1.erase live x valid z.value.erase hp
      z.value.keys rfl z.value.once s.2 src eq unique
    change (residentOrder r z.value.erase z.value.keys rfl).length≤m at num
    change s.2.length≤m at old
    obtain ⟨store,work,pk⟩:=paid z hz
    refine ⟨Nat.add_le_add store (Nat.mul_le_mul_left _ cnt),Nat.add_le_add (Nat.add_le_add work cost) ?_,
      Nat.add_le_add pk ?_⟩
    · dsimp [attributeTraffic,attributeTransfers]
      gcongr <;> assumption
    · dsimp [attributeSpace]
      have sm:=max_le num old
      gcongr <;> assumption

end MatchingPTAS.WeightBlocks

/- WeightRouterOriginalMeter -/

/-! Cumulative work and peak space on the same original-label router
execution. The finite rational input-width bound is used by the meter
only; it does not affect the sequence of states or the output law. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources WeightSparseBank
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def originalResident (b B n S v m:ℕ) :=outerResident b B n S+attributeStored v B m
def originalArrival (b B n W v m:ℕ) :=outerArrival b B n W+attributeWork v m+attributeTraffic v B m
def originalPeak (b B n S P v m:ℕ) :=outerPeak b B n S P+attributeSpace v B m

def originalRun (hb:1<b) (r:ResidentPlan D) (ids:n≤2^v) (B S:ℕ)
    (resident:A.core.State→ℕ) (init:PMF (MeteredChild A.core.State))
    (adv:A.core.State→Record n→PMF (MeteredChild A.core.State)) (xs:List (Record n)) :=
  let z:=(emptyDirectory b A.core.State,([]:List (Record n)))
  let m:=PMF.pure (⟨z,routeStorage b B n,0,routeStorage b B n⟩:MeteredChild _)
  meteredRead (orderedOriginal hb r resident init adv) m (originalDispatch hb r ids B S resident init adv) xs

set_option allowUnsafeReducibility true in
attribute [local reducible] orderedMachine keepOriginal originalRun

theorem original_run (hb:1<b) (hn:0<n) (r:ResidentPlan D) (ids:n≤2^v) (G:GraphInput n) (B:ℕ)
    (fit:∀x∈G.records,recordBound B x) (resident:A.core.State→ℕ) (init:PMF (MeteredChild A.core.State))
    (adv:A.core.State→Record n→PMF (MeteredChild A.core.State)) (S W P:ℕ)
    (child:RoutedChild (b:=b) A resident init adv S W P) (xs:List (Record n))
    (source:∀x∈xs,x∈G.records) (size:xs.length≤n*n) :
    let m:=routedLimit b n*r.limit
    let p:=originalRun hb r ids B S resident init adv xs
    let O:=orderedOriginal hb r resident init adv
    let Y:=keepOriginal (machine b hb A) (residentKeys r) (storedPacket D)
    p.map MeteredChild.value=O.read O.start xs ∧
    p.map (fun o=>eraseOriginal o.value)=Y.read Y.start xs ∧
    childLimit p (originalResident b B n S v m) (xs.length*originalArrival b B n W v m)
      (originalResident b B n S v m+originalPeak b B n S P v m) := by
  intro m p O Y
  let start:=PMF.pure (⟨(emptyDirectory b A.core.State,[]),routeStorage b B n,0,routeStorage b B n⟩:
    MeteredChild (OrderedDirectory b A.core.State × List (Record n)))
  let go:=originalDispatch hb r ids B S resident init adv
  let possible:=fun ys:List (Record n)=>ys.length≤n*n ∧ ∀x∈ys,x∈G.records
  have prefixOK (ys) (x) (ok:possible (ys++[x])):possible ys:=by
    obtain ⟨len,valid⟩:=ok
    simp only [List.length_append,List.length_singleton] at len
    exact ⟨by omega,fun y h=>valid y (List.mem_append_left _ h)⟩
  have first:start.map MeteredChild.value=O.start:=by
    change (PMF.pure _).map _=(PMF.pure _).map _;rw [PMF.pure_map,PMF.pure_map]
  have startBudget:childLimit start (originalResident b B n S v m) 0
      (originalResident b B n S v m+originalPeak b B n S P v m):=by
    intro z hz
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hz
    change routeStorage b B n≤_ ∧ 0≤0 ∧ routeStorage b B n≤_
    dsimp [originalResident,outerResident];omega
  have stage (ys)(x)(ok:possible (ys++[x])) :=original_dispatch hb hn r ids G B fit resident init adv S W P child ys
    (prefixOK ys x ok).2 (by have t:=ok.1;simp only [List.length_append,List.length_singleton] at t;omega) x (ok.2 x (by simp))
  obtain ⟨law,cost⟩:=metered_read_run O start go possible prefixOK (originalResident b B n S v m)
    (originalArrival b B n W v m) (originalPeak b B n S P v m) 0 first startBudget stage xs ⟨size,source⟩
  rw [Nat.zero_add] at cost
  refine ⟨law,?_,cost⟩
  have joint:=ordered_original_path hb r G resident init adv S W P child xs source size
  exact (PMF.map_comp (p:=p) MeteredChild.value eraseOriginal).symm.trans
    ((congrArg (PMF.map eraseOriginal) law).trans joint)

end MatchingPTAS.WeightBlocks

/- WeightRouterTrueCompletion -/

/-! At the end of this execution, use its ordered report table and its
retained original rows. The scan visits at most two candidates per
comparison. Each visits at most n original-row lookup keys. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources Resources.Serial Finset WeightSparseBank
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def trueTableTraffic (b n B v m:ℕ):=(m+2*(b+1)*(n+1)*(m+1))*(2*v+2*B+1)

def tableTraffic (ids:n≤2^v) {u:Packet b n} (a:ReportArrays u) (B:ℕ) (rows:List (Record n)) :=
  (rows.length+2*(a.candidateRows ids).length*(n+1)*(rows.length+1))*(2*v+2*B+1)

def trueBuildWork (ids:n≤2^v) {u:Packet b n} (a:ReportArrays u) (B:ℕ) :=
  a.preparationCost ids+a.trafficRows ids*ReportArrays.transferWidth b B n v

def originalReturn (D:ChildArrayDecoder A) (ids:n≤2^v)
    (z:MeteredChild (OrderedDirectory b A.core.State × List (Record n))) :=
  let a:=storedArrays D z.value.1.erase z.value.1.keys
  ((a.trueResult ids z.value.2).result.getD []).toFinset

set_option allowUnsafeReducibility true in
attribute [local reducible] orderedMachine keepOriginal originalRun machine

theorem original_completion (hb:1<b) (hn:0<n) (r:ResidentPlan D) (ids:n≤2^v) (G:GraphInput n) (B:ℕ)
    (fit:∀x∈G.records,recordBound B x) (resident:A.core.State→ℕ) (init:PMF (MeteredChild A.core.State))
    (adv:A.core.State→Record n→PMF (MeteredChild A.core.State)) (S W P:ℕ)
    (child:RoutedChild (b:=b) A resident init adv S W P) (valid:AlwaysMatching A)
    (xs:List (Record n)) (ord:xs∈G.uniformOrder.support) :
    let m:=routedLimit b n*r.limit
    let C:=originalRun hb r ids B S resident init adv xs
    let Y:=keepOriginal (machine b hb A) (residentKeys r) (storedPacket D)
    (C.map (originalReturn D ids))=(Y.read Y.start xs).bind Y.finish ∧
    ∀z∈C.support,let a:=storedArrays D z.value.1.erase z.value.1.keys
    let y:=a.trueResult ids z.value.2
    (y.result.getD []).toFinset=originalWinner G.w (storedPacket D z.value.1.erase) ∧
    z.value.2.length≤m ∧ z.work≤xs.length*originalArrival b B n W v m ∧
    z.peak≤originalResident b B n S v m+originalPeak b B n S P v m ∧
    trueBuildWork ids a B + y.gates + tableTraffic ids a B z.value.2 ≤
      ReportArrays.outerWorkLimit b B n v+trueComparisonWork b n B v m+trueTableTraffic b n B v m := by
  intro m C Y
  have perm:xs.Perm G.records.toList:=(G.uniformOrder_support xs).mp ord
  have fromG (x)(hx:x∈xs):x∈G.records:=mem_toList.mp (perm.mem_iff.mp hx)
  have room:xs.length≤n*n:=perm.length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  obtain ⟨ordered,law,cost⟩:=original_run hb hn r ids G B fit resident init adv S W P child xs fromG room
  let O:=orderedMachine hb A resident init adv
  have inspectState (z)(hz:z∈C.support) :
      let u:=storedPacket D z.value.1.erase
      let a:=storedArrays D z.value.1.erase z.value.1.keys
      let y:=a.trueResult ids z.value.2
      (y.result.getD []).toFinset=originalWinner G.w u ∧
      (y.result.getD []).toFinset=originalWinner (savedWeight z.value.2) u ∧
      z.value.2.length≤m ∧ y.gates≤trueComparisonWork b n B v m ∧ u∈(packets G b A).support:=by
    intro u a y
    have joint:eraseOriginal z.value∈(Y.read Y.start xs).support:=by
      rw [←law];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    have heard:z.value∈((orderedOriginal hb r resident init adv).read (orderedOriginal hb r resident init adv).start xs).support:=by
      rw [←ordered];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    have physical:z.value.1∈(O.read O.start xs).support:=by
      rw [←keep_original_projects O (fun t=>residentKeys r t.erase) (fun t=>storedPacket D t.erase) xs]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z.value,heard,rfl⟩
    have status:=(ordered_stream hb G A resident init adv S W P child xs fromG room).2 _ physical
    have cap:=true_run r hb G hn valid ids B fit xs ord _ joint
    change _ ∧ _ ∧ z.value.2.length≤m ∧ _ at cap
    have exactD:a=storedArrays D z.value.1.erase (routeInput b xs).keys:=congrArg (storedArrays D z.value.1.erase) status.1
    have st:(y.result.getD []).toFinset=originalWinner G.w u:=by dsimp only [y];rw [exactD];exact cap.1
    have work:y.gates≤trueComparisonWork b n B v m:=by dsimp only [y];rw [exactD];exact cap.2.1
    have empty (s)(hs:s∈(machine b hb A).start.support):residentKeys r s=∅:=by
      obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hs;exact resident_keys_empty r
    have inv:=keep_original_invariant (machine b hb A) (residentKeys r) (storedPacket D) empty
      (resident_keys_step r) (fun x=>x∈G.records) xs fromG _ joint
    have label:=original_winner_from_rows G u z.value.2 inv.2.1 (by
      intro t ht e he
      rw [inv.1];exact candidate_keys r _ t (List.mem_cons_of_mem _ ht) he)
    have reachable:z.value.1.erase∈(run (rules n b) A.core.start (step A) xs).support:=by
      rw [←(ordered_stream hb G A resident init adv S W P child xs fromG room).1]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z.value.1,physical,rfl⟩
    have packet:u∈(packets G b A).support:=by
      apply (PMF.mem_support_bind_iff _ _ _).mpr
      refine ⟨xs,ord,(PMF.mem_support_bind_iff _ _ _).mpr ⟨z.value.1.erase,reachable,?_⟩⟩
      rw [report_of_rows D];simp [u]
    exact ⟨st,st.trans label.symm,cap.2.2.1,work,packet⟩
  constructor
  · rw [←law,PMF.bind_map]
    rw [←PMF.bind_pure_comp]
    apply on_support_public
    intro z hz
    exact congrArg PMF.pure (inspectState z hz).2.1
  · intro z hz a y
    obtain ⟨st,_,len,work,packet⟩:=inspectState z hz
    obtain ⟨_,time,space⟩:=cost z hz
    have outer:=(a.measured_outer hb hn B 0 G fit A valid packet ids).2.1
    have build:trueBuildWork ids a B≤a.outerWork ids B:=by dsimp [trueBuildWork,ReportArrays.outerWork];omega
    have traffic:tableTraffic ids a B z.value.2≤trueTableTraffic b n B v m:=by
      dsimp [tableTraffic,trueTableTraffic]
      rw [show (a.candidateRows ids).length=b+1 by simp [ReportArrays.candidateRows]]
      gcongr
    exact ⟨st,len,time,space,Nat.add_le_add (Nat.add_le_add (build.trans outer) work) traffic⟩

end MatchingPTAS.WeightBlocks
