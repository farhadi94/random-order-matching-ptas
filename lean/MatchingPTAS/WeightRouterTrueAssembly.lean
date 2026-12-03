import MatchingPTAS.WeightRouterOriginalExecution
import MatchingPTAS.WeightRouterEOFListDecoder
import MatchingPTAS.WeightRouterEOFTotal

/-! Produce every child report from the actual sorted list of retained
integer record identifiers, assemble those reports in key order, and
use the original rational records from this very run for the winner. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial Resources.Serial.ProbeWires Finset WeightSparseBank UnknownLength
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def arrayReport (ids:n≤2^v) (W:ℕ) (j:Key b×ℕ×List (Record n)) :=arrayReturn ids W j.2.1 j.2.2

def actualTables (r:ReturnSource D (b^b)) (ids:n≤2^v) (s:OrderedDirectory b A.core.State) :=
  (returnJobs r s.erase s.keys rfl).map (fun j=>(j.1,(arrayReport ids (b^b) j).result))

def actualChildWork (r:ReturnSource D (b^b)) (ids:n≤2^v) (s:OrderedDirectory b A.core.State) :=
  ((returnJobs r s.erase s.keys rfl).map (fun j=>(arrayReport ids (b^b) j).gates)).sum

theorem array_work_mono {n W v L R k m:ℕ} (radius:L≤R) (rows:k≤m) :
    arrayReturnWork n W v L k≤arrayReturnWork n W v R m:=by
  have lg:indexBits (L^2*W)≤ indexBits (R^2*W):=by unfold indexBits;gcongr
  dsimp [arrayReturnWork,arrayIteration,arrayFindWork,vertexAddressWork,addressWork,navigationWidth,installWork,localCursorWork,Resources.Serial.cursorWork,tapeMemory]
  gcongr <;> first | assumption | omega

theorem actual_tables (r:ReturnSource D (b^b)) (ids:n≤2^v) (hb:1<b) (hn:0<n)
    (G:GraphInput n) (xs:List (Record n)) (source:∀x∈xs,x∈G.records)
    (s:OrderedDirectory b A.core.State) (live:s.erase∈(run (rules n b) A.core.start (step A) xs).support) :
    actualTables r ids s=(storedArrays D s.erase s.keys).table ∧
    actualChildWork r ids s≤routedLimit b n*arrayReturnWork n (b^b) v r.radiusLimit r.rowsLimit:=by
  let jobs:=returnJobs r s.erase s.keys rfl
  have one (i:s.keys.toFinset):
      let y:=s.states i
      let job:Key b×ℕ×List (Record n):=(i.val,r.radius y,r.rows y)
      let result:=arrayReport ids (b^b) job
      result.result=D.rows y ∧ result.gates≤arrayReturnWork n (b^b) v r.radiusLimit r.rowsLimit:=by
    intro y job result
    have lookup:(lookupKey i.val (materialize s.erase s.keys (fun _ h=>List.mem_toFinset.mpr h))).result=some y:=by
      rw [lookupKey_eq,materialize_lookup s.erase s.keys rfl i.val,dif_pos (show i.val∈s.erase.layout.keys from i.property)];rfl
    have reached:=stored_key_input A xs s.erase live s.keys rfl i.val y lookup
    have all:=key_input_source hb G i.val xs source
    let graph:=input G b i.val.1 i.val.2
    have int:IntegerInput graph (b^b):=by
      intro e see;obtain ⟨lo,hi,_⟩:=integer_bounds G hb i.val.1 i.val.2 e see
      exact ⟨units b i.val.1 i.val.2 (G.w e),rfl,(show 1≤b by omega).trans lo,hi.le⟩
    have evidence:=array_return ids graph (b^b) (r.radius y) int (r.rows y) (fun x h=>(all.2 x (r.source _ y reached x h)).1)
    have selected:=selected_child r ids graph int _ (fun x h=>(all.2 x h).1) y reached
    have cap:=r.limits _ y reached
    exact ⟨evidence.1.trans selected.1,evidence.2.trans (array_work_mono cap.2 cap.1)⟩
  constructor
  · have table:(storedArrays D s.erase s.keys).table=tableOfRows s.keys s.erase.layout.keys rfl (fun i=>D.rows (s.states i)):=by
      unfold storedArrays;rw [dif_pos ⟨rfl,s.once⟩];rfl
    rw [table];dsimp only [actualTables,returnJobs,tableOfRows];rw [List.map_map]
    apply List.map_congr_left;intro k _
    exact congrArg (fun rs=>(k.val,rs)) (one ⟨k.val,List.mem_toFinset.mpr k.property⟩).1
  · let cost:=arrayReturnWork n (b^b) v r.radiusLimit r.rowsLimit
    have bound:=List.sum_le_card_nsmul (jobs.map (fun j=>(arrayReport ids (b^b) j).gates)) cost (by
      intro q h;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h;obtain ⟨k,_,rfl⟩:=List.mem_map.mp hj
      exact (one ⟨k.val,List.mem_toFinset.mpr k.property⟩).2)
    have ks:s.keys.length≤routedLimit b n:=by
      have eq:=shape_law (rules n b) A.core.start (step A) xs s.erase live
      have size:s.erase.layout.keys.card≤routedLimit b n:=eq ▸ prefix_count hn hb xs
      exact (List.toFinset_card_of_nodup s.once) ▸ size
    apply bound.trans
    simp only [jobs,returnJobs,List.length_map,List.length_attach,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ks

/-- The equality is a proof field. The only data field comes from the
executed array searches in the order of the physical directory. -/
def assembled (r:ReturnSource D (b^b)) (ids:n≤2^v) (s:OrderedDirectory b A.core.State)
    (present:actualTables r ids s=(storedArrays D s.erase s.keys).table) :ReportArrays (storedPacket D s.erase) :=
  let q:=storedArrays D s.erase s.keys
  ⟨actualTables r ids s,present ▸ q.unique,present ▸ q.keyset,present ▸ q.source⟩

theorem assembled_eq (r:ReturnSource D (b^b)) (ids:n≤2^v) (s:OrderedDirectory b A.core.State)
    (h:actualTables r ids s=(storedArrays D s.erase s.keys).table) : assembled r ids s h=storedArrays D s.erase s.keys:=by
  have unique {u:Packet b n} (a b:ReportArrays u)(eq:a.table=b.table):a=b:=by cases a;cases b;cases eq;rfl
  exact unique _ _ h

set_option allowUnsafeReducibility true in
attribute [local reducible] originalRun orderedMachine keepOriginal OrderedDirectory.erase

theorem same_execution (hb:1<b) (hn:0<n) (r:ResidentPlan D) (returnSource:ReturnSource D (b^b)) (ids:n≤2^v)
    (G:GraphInput n) (B:ℕ) (fit:∀x∈G.records,recordBound B x) (resident:A.core.State→ℕ)
    (init:PMF (MeteredChild A.core.State)) (adv:A.core.State→Record n→PMF (MeteredChild A.core.State))
    (S W P:ℕ) (child:RoutedChild (b:=b) A resident init adv S W P) (valid:AlwaysMatching A)
    (xs:List (Record n)) (ord:xs∈G.uniformOrder.support) :
    let m:=routedLimit b n*r.limit
    let run:=originalRun hb r ids B S resident init adv xs
    ∀z∈run.support,∃h:actualTables returnSource ids z.value.1=(storedArrays D z.value.1.erase z.value.1.keys).table,
    let a:=assembled returnSource ids z.value.1 h
    let result:=a.trueResult ids z.value.2
    (result.result.getD []).toFinset=originalWinner G.w (storedPacket D z.value.1.erase) ∧
    z.value.2.length≤m ∧
    z.work+actualChildWork returnSource ids z.value.1+trueBuildWork ids a B+result.gates+tableTraffic ids a B z.value.2≤
      xs.length*originalArrival b B n W v m+
        routedLimit b n*arrayReturnWork n (b^b) v returnSource.radiusLimit returnSource.rowsLimit+
        ReportArrays.outerWorkLimit b B n v+trueComparisonWork b n B v m+trueTableTraffic b n B v m := by
  intro m run z hz
  have perm:xs.Perm G.records.toList:=(G.uniformOrder_support xs).mp ord
  have source (x)(hx:x∈xs):x∈G.records:=mem_toList.mp (perm.mem_iff.mp hx)
  have size:xs.length≤n*n:=perm.length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  have eq:=(original_run hb hn r ids G B fit resident init adv S W P child xs source size).2.1
  let Y:=machine b hb A
  have proj:=keep_original_projects Y (residentKeys r) (storedPacket D) xs
  have joint:eraseOriginal z.value∈((keepOriginal Y (residentKeys r) (storedPacket D)).read
      (keepOriginal Y (residentKeys r) (storedPacket D)).start xs).support:=by
    rw [←eq];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  have underlying:z.value.1.erase∈(WeightSparseBank.run (rules n b) A.core.start (step A) xs).support:=by
    change z.value.1.erase∈(Y.read Y.start xs).support
    rw [←proj];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨eraseOriginal z.value,joint,rfl⟩
  obtain ⟨table,gate⟩:=actual_tables returnSource ids hb hn G xs source z.value.1 underlying
  refine ⟨table,?_⟩
  dsimp only
  rw [assembled_eq returnSource ids z.value.1 table]
  obtain ⟨out,len,work,_,tail⟩:=(original_completion hb hn r ids G B fit resident init adv S W P child valid xs ord).2 z hz
  exact ⟨out,len,by dsimp only [m];omega⟩

end MatchingPTAS.WeightBlocks
