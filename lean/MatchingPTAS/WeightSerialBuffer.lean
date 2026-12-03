import MatchingPTAS.ResourceSerialRun
import MatchingPTAS.WeightMergeSize

/-! The two small-input fallbacks decode their stored integer rows by
the same bounded-radius search as a large copy. A single archive box
realizes their exact weight lookup, including absent edges. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength CausalCall Finset
open scoped Classical

def bufferBank {n : ℕ} (q : List (Record n)) : Bank n 1 q.length:=fun _=>.live q le_rfl

theorem buffer_rows {n : ℕ} (q : List (Record n)) : retained (bufferBank q)=q:=by
  simp [retained,bufferBank,List.finRange_succ,Box.rows]

theorem buffer_value {n W : ℕ} (G : GraphInput n) (integer : IntegerInput G W)
    (q : List (Record n)) (seen : ∀r∈q,r∈G.records) :
    retainedWeight (bufferBank q) inputUnits=bufferUnits q := by
  obtain ⟨w,bounds,original,unit⟩:=integer_table G W integer
  have agree (r : Record n) (hr : r∈q) : r.weight=G.w r.edge:=((G.mem_records r).mp (seen r hr)).2
  funext e
  by_cases he : e∈edgeSet q.toFinset
  · obtain ⟨r,hr,eq⟩:=mem_image.mp he
    have stored : e∈retainedGraph (bufferBank q):=by
      apply List.mem_toFinset.mpr
      rw [buffer_rows]
      exact List.mem_map.mpr ⟨r,List.mem_toFinset.mp hr,eq⟩
    have wt:=retainedWeight_consistent (bufferBank q) inputUnits w
      (fun x hx=>unit x (seen x (buffer_rows q ▸ hx))) stored
    have exactWeight : WeightDecoded.lower q.toFinset e=G.w e:=by
      apply le_antisymm (WeightDecoded.lower_le _ G.w (fun x hx=>(agree x (List.mem_toFinset.mp hx)).le) e he)
      rw [←eq,←agree r (List.mem_toFinset.mp hr)]
      exact WeightDecoded.le_lower _ r hr
    have inG : e∈G.edges:=eq ▸ ((G.mem_records r).mp (seen r (List.mem_toFinset.mp hr))).1
    simpa only [bufferUnits,exactWeight,original e inG,Nat.floor_natCast] using wt
  · have absent (r : Record n) (hr:r∈q) : r.edge≠e:=fun eq=>he (eq ▸ mem_image_of_mem _ (List.mem_toFinset.mpr hr))
    have zero : (q.find? (fun r=>decide (r.edge=e)))=none:=List.find?_eq_none.mpr (by simpa using absent)
    have empty : q.toFinset.filter (fun r=>r.edge=e)=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro r here
      exact absent r (List.mem_toFinset.mp (mem_filter.mp here).1) (mem_filter.mp here).2
    simp [retainedWeight,buffer_rows,zero,bufferUnits,WeightDecoded.lower,empty]

theorem buffer_circuit {n v : ℕ} (ids : n≤2^v) (G : GraphInput n) (W L u : ℕ) (integer : IntegerInput G W)
    (q : List (Record n)) (seen : ∀r∈q,r∈G.records) (fits : L^2*W<2^u) :
    let E:=edgeSet q.toFinset
    let run:=solveArchive ids (bufferBank q) inputUnits u L E (W*n) ∅ 0
    run.result=bufferAnswer L W q ∧ run.gates≤W*n*(((n+1)^L+1)*probeGates n 1 q.length v u L q.length) := by
  intro E run
  have size : E.card≤q.length:=card_image_le.trans (List.toFinset_card_le q)
  obtain ⟨out,cost⟩:=solve_archive ids (bufferBank q) inputUnits u W L q.length E ∅ size (empty_subset _) (W*n) 0
    (known_units_bound G W integer _ (fun r hr=>seen r (buffer_rows q ▸ hr))) fits
  rw [buffer_value G integer q seen] at out
  exact ⟨out.trans (fast_buffer_answer q L W),by simpa only [Nat.zero_add] using cost⟩

end MatchingPTAS.WeightBlocks
