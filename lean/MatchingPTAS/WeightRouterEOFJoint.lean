import MatchingPTAS.WeightRouterEOFRawReports
import MatchingPTAS.WeightRouterEOFMeasured
import MatchingPTAS.WeightRouterEOFRecovery
import MatchingPTAS.WeightRoutedArrival

/-! Every live directory entry contributes its actual selected source,
known-range local solve and weighted-label extraction, then the single
outer renderer is run on precisely those records. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank Finset
variable {n b v : ℕ}

def returnJobs {A:Labeled n} {D:ChildArrayDecoder A} {W:ℕ} (r:ReturnSource D W)
    (s:State (Key b) A.core.State) (ks:List (Key b)) (same:ks.toFinset=s.layout.keys) :=
  ks.attach.map (fun k=>
    let y:=s.values ⟨k.val,same ▸ List.mem_toFinset.mpr k.property⟩
    (k.val,r.radius y,r.rows y))

private theorem integer_input (hb:1<b) (G:GraphInput n) (k:Key b) :
    IntegerInput (input G b k.1 k.2) (b^b) := by
  intro e he
  have z:=integer_bounds G hb k.1 k.2 e he
  exact ⟨units b k.1 k.2 (G.w e),rfl,(show 1≤b by omega).trans z.1,z.2.1.le⟩

private theorem sum_map_le {α:Type} (xs:List α) (f g:α→ℕ) (each:∀x∈xs,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>exact Nat.add_le_add (each x List.mem_cons_self) (ih (fun a h=>each a (List.mem_cons_of_mem _ h)))

theorem recovery_mono (n v W:ℕ) {L R m M:ℕ} (reg:L≤R) (rows:m≤M) :
    recoverLimit n v W L m ≤ recoverLimit n v W R M := by
  have log: indexBits (L^2*W) ≤ indexBits (R^2*W):=by
    unfold indexBits
    gcongr
  dsimp [recoverLimit,probeGates,maskGates]
  gcongr <;> first | assumption | omega

theorem physical_child_costs (hb:1<b) (hn:0<n) (ids:n≤2^v) (G:GraphInput n) (B:ℕ) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (D:ChildArrayDecoder A) (r:ReturnSource D (b^b))
    (q:List (Record n)) (fromG:∀x∈q,x∈G.records) (p) (reached:p∈(numericalRun b A q).support) :
    ∃eq:p.2.keys.toFinset=p.1.layout.keys,
    let jobs:=returnJobs r p.1 p.2.keys eq
    let f:=fun (j:Key b×ℕ×List (Record n))=>maskOutput ids (b^b) j.2.1 j.2.2
    (storedArrays D p.1 p.2.keys).table=jobs.map (fun j=>(j.1,(f j).result)) ∧
    (jobs.map (fun j=>(f j).gates)).sum≤(jobs.map (fun j=>recoverLimit n v (b^b) j.2.1 j.2.2.length)).sum ∧
    (jobs.map (fun j=>(f j).gates)).sum≤(b*(b+Nat.log b n+1))*recoverLimit n v (b^b) r.radiusLimit r.rowsLimit := by
  let safe:=fun x (hx:x∈q)=>fit x (fromG x hx)
  obtain ⟨eq,_,table⟩:=stored_on_run hb hn D B q safe p reached
  have hr:=reached
  rw [physical_weight_run hb hn A B q safe] at hr
  obtain ⟨s,hs,ep⟩:=(PMF.mem_support_map_iff _ _ _).mp hr
  subst p
  have each (i:s.layout.keys) :
      let y:=s.values i
      let job:=maskOutput ids (b^b) (r.radius y) (r.rows y)
      job.result=D.rows y ∧ job.gates≤recoverLimit n v (b^b) (r.radius y) (r.rows y).length ∧
        job.gates≤recoverLimit n v (b^b) r.radiusLimit r.rowsLimit := by
    intro y job
    let ks:=(routeInput b q).keys
    let prev:=materialize s ks (fun k h=>eq ▸ List.mem_toFinset.mpr h)
    have found : (lookupKey i.val prev).result=some y:=by
      rw [lookupKey_eq,materialize_lookup s ks eq i.val,dif_pos i.property]
    have live:=stored_key_input A q s hs ks eq i.val y found
    have present:=key_input_source hb G i.val q fromG
    have gate:=selected_child r ids (input G b i.val.1 i.val.2) (integer_input hb G i.val) _ (fun x hx=>(present.2 x hx).1) y live
    have lim:=r.limits _ y live
    exact ⟨gate.1,gate.2,gate.2.trans (recovery_mono _ _ _ lim.2 lim.1)⟩
  refine ⟨eq,?_⟩
  intro jobs f
  constructor
  · rw [table]
    unfold tableOfRows jobs returnJobs
    rw [List.map_map]
    apply List.map_congr_left
    intro k _
    exact congrArg (fun z=>(k.val,z)) (each ⟨k.val,eq ▸ List.mem_toFinset.mpr k.property⟩).1.symm
  · constructor
    · apply sum_map_le
      intro j member
      obtain ⟨k,_,rfl⟩:=List.mem_map.mp member
      exact (each ⟨k.val,eq ▸ List.mem_toFinset.mpr k.property⟩).2.1
    · have per (m)(hm:m∈jobs.map (fun j=>(f j).gates)):m≤recoverLimit n v (b^b) r.radiusLimit r.rowsLimit:=by
        obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hm
        obtain ⟨k,_,rfl⟩:=List.mem_map.mp hj
        exact (each ⟨k.val,eq ▸ List.mem_toFinset.mpr k.property⟩).2.2
      have charge:=List.sum_le_card_nsmul _ _ per
      have ct:jobs.length≤b*(b+Nat.log b n+1):=by
        have trace:=unknown_range_trace hb hn B q safe
        have lim: (routeInput b q).keys.length≤b*(b+Nat.log b n+1):=by
          rw [←List.toFinset_card_of_nodup trace.2.2.1,trace.2.1];exact prefix_count hn hb q
        simpa [jobs,returnJobs] using lim
      exact charge.trans (by simp only [List.length_map,smul_eq_mul];exact Nat.mul_le_mul_right _ ct)

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open Resources WeightBlocks WeightSparseBank
theorem charged_fair_assembly {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts B v:ℕ) (hn:0<n)
    (G:GraphInput n) (fit:∀x∈G.records,recordBound B x) (ids:n≤2^v)
    (q:List (Record n)) (order:q∈G.uniformOrder.support) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    let D:=fairEOFDecoder t hb I n h Q threshold shortRadius endRadius attempts
    let r:=fairSourcePlan t hb I n h Q threshold shortRadius endRadius attempts
    ∀p∈(numericalRun b A q).support,∃eq:p.2.keys.toFinset=p.1.layout.keys,
      let a:=storedArrays D p.1 p.2.keys
      let jobs:=returnJobs r p.1 p.2.keys eq
      let f:=fun (j:Key b×ℕ×List (Record n))=>maskOutput ids (b^b) j.2.1 j.2.2
      a.table=jobs.map (fun j=>(j.1,(f j).result)) ∧
      ((a.measuredResult ids).result.getD []).toFinset=render (by omega) (storedPacket D p.1) ∧
      (jobs.map (fun j=>(f j).gates)).sum+a.outerWork ids B≤
        (jobs.map (fun j=>recoverLimit n v (b^b) j.2.1 j.2.2.length)).sum+ReportArrays.outerWorkLimit b B n v ∧
      (jobs.map (fun j=>(f j).gates)).sum+a.outerWork ids B≤
        (b*(b+Nat.log b n+1))*recoverLimit n v (b^b) r.radiusLimit r.rowsLimit+ReportArrays.outerWorkLimit b B n v ∧
      ReportArrays.rawBits n b v+a.outerBits B v≤ReportArrays.rawBits n b v+ReportArrays.outerBitsLimit b B n h v := by
  intro A D r p live
  have input (x)(hx:x∈q):x∈G.records:=Finset.mem_toList.mp (((G.uniformOrder_support q).mp order).mem_iff.mp hx)
  obtain ⟨eq,labels,paid,uniform⟩:=physical_child_costs (by omega:1<b) hn ids G B fit A D r q input p live
  let z:Σu:Packet b n,ReportArrays u:=⟨storedPacket D p.1,storedArrays D p.1 p.2.keys⟩
  have yes:z∈(endTables G b A D).support:=(PMF.mem_support_bind_iff _ _ _).mpr
    ⟨q,order,(PMF.mem_support_map_iff _ _ _).mpr ⟨p,live,rfl⟩⟩
  obtain ⟨answer,outer,scratch⟩:=measured_fair_terminal t hb I n h Q threshold shortRadius endRadius attempts B v hn G fit ids z yes
  exact ⟨eq,labels,answer,Nat.add_le_add paid outer,Nat.add_le_add uniform outer,Nat.add_le_add_left scratch _⟩
end MatchingPTAS.CausalCall
