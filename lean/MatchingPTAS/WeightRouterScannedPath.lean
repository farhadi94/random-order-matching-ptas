import MatchingPTAS.WeightRouterOriginalExecution
import MatchingPTAS.WeightRouterResidentScan
import MatchingPTAS.WeightRouterPhysicalFinish

/- WeightRouterScannedAttributes -/

/-! Materialize original identifiers by traversing the actual held record
arrays. Empty buffers consume address reads. Each visited integer record
pays both the read of its fields and the copy of its edge identifier. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Resources Resources.Serial Finset
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def sectionsOn (r:ResidentPlan D) (scan:ResidentScan r) (z:OrderedDirectory b A.core.State) :=
  z.keys.attach.flatMap (fun k=>scan.sections (z.states ⟨k.val,List.mem_toFinset.mpr k.property⟩))

def gatherUnit (b v:ℕ):=4*v+2*indexBits (b^b)+3
def headerUnit (b n v h:ℕ):=8*(indexBits (routedLimit b n*(h+1))+v+indexBits (b^b)+1)

def gather (r:ResidentPlan D) (scan:ResidentScan r) (z:OrderedDirectory b A.core.State) (v:ℕ) :=
  let sections:=sectionsOn r scan z
  let records:=sections.flatten
  (⟨records.map Record.edge,(z.keys.length+sections.length+1)*headerUnit b n v scan.headers+records.length*gatherUnit b v⟩:
    WithGates (List (Edge n)))

def gatherLimit (b n v h m:ℕ) :=
  (routedLimit b n+routedLimit b n*h+1)*headerUnit b n v h+m*gatherUnit b v

def gatherPeak (b n v h m:ℕ) :=
  (routedLimit b n+routedLimit b n*h+1)*headerUnit b n v h+(m+1)*(2*v+2*indexBits (b^b)+1)

theorem gather_value (r:ResidentPlan D) (sc:ResidentScan r) (z:OrderedDirectory b A.core.State) (v:ℕ) :
    (gather r sc z v).result=residentOrder r z.erase z.keys rfl:=by
  dsimp only [gather,sectionsOn,residentOrder,OrderedDirectory.erase]
  induction z.keys.attach with
  |nil=>rfl
  |cons i is ih=>simp only [List.flatMap_cons,List.flatten_append,List.map_append,sc.view,ih]

theorem gather_cost (r:ResidentPlan D) (sc:ResidentScan r) (s:OrderedDirectory b A.core.State) (v:ℕ)
    (small:s.keys.length≤routedLimit b n) (rows:(residentOrder r s.erase s.keys rfl).length≤routedLimit b n*r.limit) :
    (gather r sc s v).gates≤gatherLimit b n v sc.headers (routedLimit b n*r.limit) := by
  have headers:(sectionsOn r sc s).length≤s.keys.length*sc.headers:=by
    dsimp [sectionsOn];rw [List.length_flatMap]
    have add:=List.sum_le_card_nsmul (s.keys.attach.map (fun i=>(sc.sections (s.states ⟨i.val,List.mem_toFinset.mpr i.property⟩)).length)) sc.headers (by
      intro x hx;obtain ⟨k,_,rfl⟩:=List.mem_map.mp hx;exact sc.count _)
    simpa only [Function.comp_def,List.length_map,List.length_attach,smul_eq_mul] using add
  have raw:(sectionsOn r sc s).flatten.length≤routedLimit b n*r.limit:=by
    have eq:=congrArg List.length (gather_value r sc s v)
    change ((sectionsOn r sc s).flatten.map Record.edge).length=_ at eq
    rw [List.length_map] at eq;exact eq ▸ rows
  change (s.keys.length+(sectionsOn r sc s).length+1)*headerUnit b n v sc.headers+_≤_
  dsimp only [gatherLimit]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.add_le_add small
    (headers.trans (Nat.mul_le_mul_right _ small))))) (Nat.mul_le_mul_right _ raw)

def scannedAttribute (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (B:ℕ)
    (old:List (Record n)) (x:Record n) (z:MeteredChild (OrderedDirectory b A.core.State)) :
      MeteredChild (OrderedDirectory b A.core.State×List (Record n)) :=
  let addresses:=gather r sc z.value v
  let table:=carryRows ids addresses.result old x
  let workspace:=(z.value.keys.length+(sectionsOn r sc z.value).length+1)*headerUnit b n v sc.headers+
    (addresses.result.length+1)*(2*v+2*indexBits (b^b)+1)
  ⟨(z.value,table.result),z.stored+attributeStored v B table.result.length,
    z.work+table.gates+attributeTransfers v B addresses.result.length old.length+addresses.gates,
    z.peak+attributeSpace v B (max addresses.result.length old.length)+workspace⟩

def scanDispatch (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (B S:ℕ)
    (resident:A.core.State→ℕ) (init:PMF (MeteredChild A.core.State)) (adv:A.core.State→Record n→PMF (MeteredChild A.core.State))
    (s:OrderedDirectory b A.core.State×List (Record n)) (x:Record n) :=
  (billedDispatch hb A B S resident init adv s.1 x).map (scannedAttribute r sc ids B s.2 x)

theorem same_attribute (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (B:ℕ)
    (s:List (Record n)) (x:Record n) (z:MeteredChild (OrderedDirectory b A.core.State)) :
    let a:=scannedAttribute r sc ids B s x z
    let p:=attributed r ids B s x z
    a.value=p.value ∧ a.stored=p.stored ∧ a.work=p.work+(gather r sc z.value v).gates ∧
    a.peak≤p.peak+(gather r sc z.value v).gates+gatherUnit b v := by
  dsimp only [scannedAttribute,attributed];rw [gather_value]
  refine ⟨rfl,rfl,rfl,?_⟩
  let u:=2*v+2*indexBits (b^b)+1
  have le:u≤gatherUnit b v:=by dsimp [u,gatherUnit];omega
  have len:(residentOrder r z.value.erase z.value.keys rfl).length=(sectionsOn r sc z.value).flatten.length:=by
    rw [←gather_value r sc z.value v];exact List.length_map ..
  rw [len];dsimp only [gather]
  have total:=Nat.mul_le_mul_left (sectionsOn r sc z.value).flatten.length le
  change _+(_+((sectionsOn r sc z.value).flatten.length+1)*u)≤_+(_+_)+_
  have both:((sectionsOn r sc z.value).flatten.length+1)*u≤(sectionsOn r sc z.value).flatten.length*gatherUnit b v+gatherUnit b v:=by rw [Nat.add_one_mul];exact Nat.add_le_add total le
  omega

end MatchingPTAS.WeightBlocks

/- WeightRouterScannedStream -/

namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Resources Resources.Serial Finset
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

set_option allowUnsafeReducibility true in
attribute [local reducible] orderedMachine keepOriginal OrderedDirectory.erase originalRun

def scannedRun (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (B S:ℕ)
    (resident:A.core.State→ℕ) (init:PMF (MeteredChild A.core.State)) (adv:A.core.State→Record n→PMF (MeteredChild A.core.State)) (xs:List (Record n)) :=
  let z:=(emptyDirectory b A.core.State,([]:List (Record n)))
  let start:=PMF.pure (⟨z,routeStorage b B n,0,routeStorage b B n⟩:MeteredChild _)
  meteredRead (orderedOriginal hb r resident init adv) start (scanDispatch hb r sc ids B S resident init adv) xs

theorem scanned_step (hb:1<b) (hn:0<n) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v)
    (G:GraphInput n) (B:ℕ) (fit:∀x∈G.records,recordBound B x) (resident:A.core.State→ℕ)
    (init:PMF (MeteredChild A.core.State)) (adv:A.core.State→Record n→PMF (MeteredChild A.core.State))
    (S W P:ℕ) (child:RoutedChild (b:=b) A resident init adv S W P) (xs:List (Record n))
    (source:∀x∈xs,x∈G.records) (room:xs.length<n*n) (x:Record n) (new:x∈G.records) :
    let m:=routedLimit b n*r.limit
    let add:=gatherLimit b n v sc.headers m
    let O:=orderedOriginal hb r resident init adv
    ∀s∈(O.read O.start xs).support,
    let q:=scanDispatch hb r sc ids B S resident init adv s x
    q.map MeteredChild.value=O.step s x ∧ childLimit q (originalResident b B n S v m)
      (originalArrival b B n W v m+add) (originalPeak b B n S P v m+add+gatherUnit b v):=by
  intro m add O s hs q
  let H:=orderedMachine hb A resident init adv
  have here:s.1∈(H.read H.start xs).support:=by
    rw [←keep_original_projects H (fun z=>residentKeys r z.erase) (fun z=>storedPacket D z.erase) xs]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩
  let update:=billedDispatch hb A B S resident init adv s.1 x
  have eq:=(billed_dispatch hb hn G B fit A resident init adv S W P child xs source room x new s.1 here).1
  obtain ⟨routeEq,cost⟩:=original_dispatch hb hn r ids G B fit resident init adv S W P child xs source room x new s hs
  have gathers (z)(hz:z∈update.support) : (gather r sc z.value v).gates≤add:=by
    have got:z.value∈(H.step s.1 x).support:=by
      rw [←eq];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    have next:z.value∈(H.read H.start (xs++[x])).support:=by
      rw [H.read_append];exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨s.1,here,got⟩
    have fromG (w)(hw:w∈xs++[x]):w∈G.records:=by
      rcases List.mem_append.mp hw with h|h;exact source _ h;simpa only [List.mem_singleton.mp h] using new
    have count:(xs++[x]).length≤n*n:=by simpa using room
    have law:=(ordered_stream hb G A resident init adv S W P child (xs++[x]) fromG count).1
    have alive:z.value.erase∈(WeightSparseBank.run (rules n b) A.core.start (step A) (xs++[x])).support:=by
      rw [←law];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z.value,next,rfl⟩
    have shape:=shape_law (rules n b) A.core.start (step A) _ z.value.erase alive
    have num:z.value.keys.length≤routedLimit b n:=by
      rw [←List.toFinset_card_of_nodup z.value.once]
      change z.value.erase.layout.keys.card≤_
      rw [shape];exact prefix_count hn hb _
    have row:=(reached_resident_order r (xs++[x]) z.value.erase z.value.keys rfl alive).trans (Nat.mul_le_mul_right _ num)
    exact gather_cost r sc z.value v num row
  constructor
  · change (update.map (scannedAttribute r sc ids B s.2 x)).map MeteredChild.value=_
    have eq':(update.map (attributed r ids B s.2 x)).map MeteredChild.value=O.step s x:=routeEq
    rw [←eq',PMF.map_comp,PMF.map_comp]
    exact congrArg (fun g=>update.map g) (funext (fun z=>(same_attribute r sc ids B s.2 x z).1))
  · intro y hy
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hy
    have ok:attributed r ids B s.2 x z∈(originalDispatch hb r ids B S resident init adv s x).support:=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    obtain ⟨stored,wk,peak⟩:=cost _ ok
    obtain ⟨_,st,fee,top⟩:=same_attribute r sc ids B s.2 x z
    exact ⟨st ▸ stored,fee ▸ Nat.add_le_add wk (gathers _ hz),top.trans (Nat.add_le_add_right (Nat.add_le_add peak (gathers _ hz)) _)⟩

theorem scanned_run (hb:1<b) (hn:0<n) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v)
    (G:GraphInput n) (B:ℕ) (fit:∀x∈G.records,recordBound B x) (resident:A.core.State→ℕ)
    (init:PMF (MeteredChild A.core.State)) (adv:A.core.State→Record n→PMF (MeteredChild A.core.State))
    (S W P:ℕ) (child:RoutedChild (b:=b) A resident init adv S W P) (xs:List (Record n))
    (source:∀x∈xs,x∈G.records) (room:xs.length≤n*n) :
    let m:=routedLimit b n*r.limit
    let add:=gatherLimit b n v sc.headers m
    let O:=orderedOriginal hb r resident init adv
    let q:=scannedRun hb r sc ids B S resident init adv xs
    q.map MeteredChild.value=O.read O.start xs ∧
    childLimit q (originalResident b B n S v m) (xs.length*(originalArrival b B n W v m+add))
      (originalResident b B n S v m+(originalPeak b B n S P v m+add+gatherUnit b v)):=by
  intro m add O q
  let start:=PMF.pure (⟨(emptyDirectory b A.core.State,[]),routeStorage b B n,0,routeStorage b B n⟩:
    MeteredChild (OrderedDirectory b A.core.State × List (Record n)))
  let go:=scanDispatch hb r sc ids B S resident init adv
  let possible:=fun ys:List (Record n)=>ys.length≤n*n ∧ ∀x∈ys,x∈G.records
  have past (ys)(x)(ok:possible (ys++[x])):possible ys:=by
    obtain ⟨len,h⟩:=ok
    simp only [List.length_append,List.length_singleton] at len
    exact ⟨by omega,fun y hy=>h y (List.mem_append_left _ hy)⟩
  have first:start.map MeteredChild.value=O.start:=by
    change (PMF.pure _).map _=(PMF.pure _).map _;rw [PMF.pure_map,PMF.pure_map]
  have small:childLimit start (originalResident b B n S v m) 0
      (originalResident b B n S v m+(originalPeak b B n S P v m+add+gatherUnit b v)):=by
    intro z hz;obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hz
    change routeStorage b B n≤_ ∧ 0≤0 ∧ routeStorage b B n≤_
    dsimp [originalResident,outerResident];omega
  have grow (ys)(x)(ok:possible (ys++[x])):=scanned_step hb hn r sc ids G B fit resident init adv S W P child ys
    (past ys x ok).2 (by have t:=ok.1;simp only [List.length_append,List.length_singleton] at t;omega) x (ok.2 x (by simp))
  obtain ⟨eq,paid⟩:=metered_read_run O start go possible past (originalResident b B n S v m) (originalArrival b B n W v m+add)
    (originalPeak b B n S P v m+add+gatherUnit b v) 0 first small grow xs ⟨room,source⟩
  rw [Nat.zero_add] at paid
  exact ⟨eq,paid⟩

end MatchingPTAS.WeightBlocks
