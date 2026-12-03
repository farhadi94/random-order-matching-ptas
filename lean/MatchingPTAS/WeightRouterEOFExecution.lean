import MatchingPTAS.WeightRouterEOFLaw
import MatchingPTAS.WeightRouterTrajectory
import MatchingPTAS.WeightOutputFeasible

/-! The actual numerical router fixes the traversal order at the end
of the stream. Each live child exposes its selected physical records.
Together these determine both the distribution of report tables and
the final selected matching without additional draws. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset Resources UnknownLength WeightSparseBank
variable {b n : ℕ} {A:Labeled n}

abbrev storedPacket (D:ChildArrayDecoder A) (s:State (Key b) A.core.State) :=
  packetOfRows s.layout.keys (fun i=>D.rows (s.values i))

def presentRows (keys:List (Key b)) (K:Finset (Key b)) (same:keys.toFinset=K)
    (once:keys.Nodup) (z:K→List (Record n)) (one:∀i,(z i).Nodup) : ReportArrays (packetOfRows K z) := by
  let rows:=tableOfRows keys K same z
  have ids:rows.map Prod.fst=keys:=by simpa only [rows,tableOfRows,List.map_map,Function.comp_def] using List.attach_map_subtype_val keys
  refine ⟨rows,ids ▸ once,ids ▸ same,?_⟩
  intro p hp
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
  have seen : i.val∈K:=same ▸ List.mem_toFinset.mpr i.property
  change (z ⟨i.val,seen⟩).Perm (lookup (packetOfRows K z) i.val).toList
  unfold lookup
  change (z ⟨i.val,seen⟩).Perm ((if h:i.val∈K then (z ⟨i.val,h⟩).toFinset else ∅).toList)
  rw [dif_pos seen]
  exact List.perm_of_nodup_nodup_toFinset_eq (one _) (nodup_toList _) (by simp)

def storedArrays (D:ChildArrayDecoder A) (s:State (Key b) A.core.State) (ks:List (Key b)) : ReportArrays (storedPacket D s) :=
  if h:ks.toFinset=s.layout.keys ∧ ks.Nodup then
    presentRows ks s.layout.keys h.1 h.2 (fun i=>D.rows (s.values i)) (fun _=>D.unique _)
  else presentRows s.layout.keys.toList s.layout.keys (by simp) (nodup_toList _) (fun i=>D.rows (s.values i)) (fun _=>D.unique _)

theorem stored_on_run (hb:1<b) (hn:0<n) (D:ChildArrayDecoder A) (B:ℕ) (q:List (Record n))
    (fit:∀x∈q,recordBound B x) (p) (yes:p∈(numericalRun b A q).support) :
    ∃h:p.2.keys.toFinset=p.1.layout.keys, p.2.keys.Nodup ∧
      (storedArrays D p.1 p.2.keys).table=tableOfRows p.2.keys p.1.layout.keys h (fun i=>D.rows (p.1.values i)) := by
  rw [physical_weight_run hb hn A B q fit] at yes
  obtain ⟨s,hs,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp yes
  have sh:=shape_law (rules n b) A.core.start (step A) q s hs
  have t:=unknown_range_trace hb hn B q fit
  have keys: (routeInput b q).keys.toFinset=s.layout.keys:=t.2.1.trans (congrArg Layout.keys sh.symm)
  refine ⟨keys,t.2.2.1,?_⟩
  simp [storedArrays,storedPacket,keys,t.2.2.1,presentRows]

private theorem family_pure {j:ℕ} {α:Type} (r:Fin j→α) :
    drawFamily (fun _=>α) (fun i=>PMF.pure (r i))=PMF.pure r:=by
  induction j with
  | zero=>simp only [drawFamily];congr 1;funext i;exact i.elim0
  | succ j ih=>
    rw [drawFamily,PMF.pure_bind,ih,PMF.pure_map]
    congr 1;funext i;exact Fin.cases rfl (fun _=>rfl) i

theorem report_of_rows (D:ChildArrayDecoder A) (s:State (Key b) A.core.State) :
    report A s=PMF.pure (storedPacket D s) := by
  unfold report drawOn
  simp_rw [←D.observation]
  rw [family_pure,PMF.pure_map,PMF.pure_map]
  simp [storedPacket,packetOfRows]

def endTables (G:GraphInput n) (b:ℕ) (A:Labeled n) (D:ChildArrayDecoder A) : PMF (Σu:Packet b n,ReportArrays u) :=
  G.uniformOrder.bind (fun q=>(numericalRun b A q).map (fun p=>⟨storedPacket D p.1,storedArrays D p.1 p.2.keys⟩))

theorem end_tables (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (D:ChildArrayDecoder A) : (endTables G b A D).map Sigma.fst=packets G b A := by
  unfold endTables packets
  rw [PMF.map_bind]
  apply on_support_public
  intro q hq
  have perm: q.Perm G.records.toList :=(G.uniformOrder_support _).mp hq
  have qfit (x)(hx:x∈q):recordBound B x:=fit x (mem_toList.mp (perm.mem_iff.mp hx))
  rw [physical_weight_run hb hn A B q qfit,PMF.map_comp,PMF.map_comp]
  unfold reports
  have terminal:(report A : State (Key b) A.core.State → PMF (Packet b n)) = fun s=>PMF.pure (storedPacket D s):=funext (report_of_rows D)
  rw [terminal];rfl

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open Finset WeightBlocks Resources

theorem concrete_fair_eof {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts B v:ℕ) (hn:0<n)
    (G:GraphInput n) (fit:∀x∈G.records,recordBound B x) (ids:n≤2^v) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    let D:=fairEOFDecoder t hb I n h Q threshold shortRadius endRadius attempts
    let big:=fun N=>t.fairLabeled I n (h+1) Q N attempts inputUnits
    let μ:=endTables G b A D
    μ.map (fun z=>((z.2.finishArrays ids).result.getD []).toFinset)=(wrapped hb n threshold shortRadius endRadius h big).output G ∧
    μ.map Sigma.fst=packets G b A ∧
    ∀z∈μ.support,let a:=z.2
      ((a.finishArrays ids).result.getD []).toFinset=render (by omega) z.1 ∧
      (scanExponent a.keys).gates+a.preparationCost ids+(a.finishArrays ids).gates≤ReportArrays.terminalGates b B n v ∧
      ((a.candidateRows ids).map List.length).sum≤(b+1)*n := by
  intro A D big μ
  have equal:=end_tables (by omega : 1<b) hn B G fit A D
  refine ⟨fair_arrays_output t hb I n h Q threshold shortRadius endRadius attempts B v hn G fit ids μ equal,equal,?_⟩
  intro z yes
  have support:z.1∈(packets G b A).support:=equal ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨z,yes,rfl⟩
  exact routed_fair_terminal t hb I n h Q threshold shortRadius endRadius attempts B v hn G fit ids _ support _

theorem concrete_fair_feasible {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts B v:ℕ) (hn:0<n)
    (G:GraphInput n) (fit:∀x∈G.records,recordBound B x) (ids:n≤2^v) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    let D:=fairEOFDecoder t hb I n h Q threshold shortRadius endRadius attempts
    ∀z∈(endTables G b A D).support,Feasible G.edges ((z.2.finishArrays ids).result.getD []).toFinset := by
  intro A D z yes
  have hb':1<b:=by omega
  have ok:=concrete_fair_eof t hb I n h Q threshold shortRadius endRadius attempts B v hn G fit ids
  have packet:z.1∈(packets G b A).support:=ok.2.1 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨z,yes,rfl⟩
  rw [(ok.2.2 z yes).1]
  apply output_always_feasible G hb' A
  rw [machine_output]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z.1,packet,rfl⟩

theorem concrete_fair_buffers {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts B v:ℕ) (hn:0<n)
    (G:GraphInput n) (fit:∀x∈G.records,recordBound B x) (ids:n≤2^v) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    let D:=fairEOFDecoder t hb I n h Q threshold shortRadius endRadius attempts
    ∀z∈(endTables G b A D).support,let a:=z.2
      a.trafficRows ids*ReportArrays.transferWidth b B n v≤ReportArrays.trafficBound b n*ReportArrays.transferWidth b B n v ∧
      ReportArrays.assemblyBits b B n v a.outputWidth≤
        100*(b+indexBits (b^b)+2)^4*(n+1)*(B+v+1)*(Nat.log b n+v+1) := by
  intro A D z yes
  have equal:=end_tables (by omega : 1<b) hn B G fit A D
  have support:z.1∈(packets G b A).support:=equal ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨z,yes,rfl⟩
  exact routed_fair_buffers t hb I n h Q threshold shortRadius endRadius attempts B v hn G fit ids _ support _

end MatchingPTAS.CausalCall
