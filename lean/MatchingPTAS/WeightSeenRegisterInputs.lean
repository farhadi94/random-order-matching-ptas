import MatchingPTAS.WeightSeenRows
import MatchingPTAS.WeightStreamingProgram
import MatchingPTAS.WeightDecoderPeak

/-! Register invariants on the actual state passed to the original-weight
finalizer. The price used in the proof is computed from the same orders. -/
namespace MatchingPTAS.WeightBlocks.StreamingProgram
open Resources Resources.Serial UnknownLength WeightSparseBank Finset
variable {n:ℕ}
set_option allowUnsafeReducibility true in
attribute [local reducible] orderedMachine keepOriginal

private theorem member_width (xs:List (InputFraction n)) :
    ∀a∈xs,a.width≤(xs.map InputFraction.width).foldl max 0:=by
  induction xs using List.reverseRecOn with
  |nil=>simp
  |append_singleton ys a ih=>
    intro z hz
    simp only [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rcases List.mem_append.mp hz with earlier|now
    · exact (ih z earlier).trans (le_max_left ..)
    · obtain rfl:=List.mem_singleton.mp now
      exact le_max_right ..

theorem seen_register_inputs (p:StreamingProgram n) (hn:0<n) (G:GraphInput n) (xs:List (InputFraction n))
    (order:xs.map InputFraction.record∈G.uniformOrder.support) (T P:ℕ)
    (fund:RoutedChild (b:=p.b) p.child p.childReader.resident p.childReader.start p.childReader.step p.storage T P) :
    let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
    ∀z∈bank.2.support,let s:=z.value.1
    s.erase∈(run (rules n p.b) p.child.core.start (step p.child) (xs.map InputFraction.record)).support ∧
    storedPacket p.decoder s.erase∈(packets G p.b p.child).support ∧
    (readReports p.source p.finalReader p.ids s).result=(storedArrays p.decoder s.erase s.keys).table ∧
    (∀y∈z.value.2,recordBound bank.1 y) ∧ (∀y∈G.records,recordBound bank.1 y):=by
  intro bank z visited s
  let H:=bank.1
  let raw:=xs.map InputFraction.record
  let c:=p.childReader
  let O:=orderedOriginal p.base p.resident c.resident c.start c.step
  let A:=orderedMachine p.base p.child c.resident c.start c.step
  have perm:raw.Perm G.records.toList:=(G.uniformOrder_support raw).mp order
  have src (x)(hx:x∈raw):x∈G.records:=mem_toList.mp (perm.mem_iff.mp hx)
  have room:raw.length≤n*n:=perm.length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  have fits (x)(hx:x∈G.records): recordBound H x:=by
    obtain ⟨a,ha,same⟩:=List.mem_map.mp (perm.mem_iff.mpr (mem_toList.mpr hx))
    exact same ▸ stream_prefix_fits p.base p.resident p.scan p.ids p.storage c xs a ha
  have width (a)(ha:a∈xs):a.width≤H:=by
    change a.width≤(seenPrefix p.base p.resident p.scan p.ids p.storage c xs).1
    rw [prefix_width];exact member_width xs a ha
  have same:bank.2.map MeteredChild.value=O.read O.start raw:=
    (seen_prefix p.base p.resident p.scan p.ids p.storage c xs H width).2.1.trans
      (read_original_words p.base hn p.resident p.scan p.ids H p.storage T P G fits c fund xs width src
        (by simpa [raw] using room)).1
  have joined:z.value∈(O.read O.start raw).support:=by
    rw [←same];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,visited,rfl⟩
  have heard:s∈(A.read A.start raw).support:=by
    rw [←keep_original_projects A (fun y=>residentKeys p.resident y.erase) (fun y=>storedPacket p.decoder y.erase) raw]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z.value,joined,rfl⟩
  have live:s.erase∈(run (rules n p.b) p.child.core.start (step p.child) raw).support:=by
    rw [←(ordered_stream p.base G p.child c.resident c.start c.step p.storage T P fund raw src room).1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,heard,rfl⟩
  have archived:storedPacket p.decoder s.erase∈(packets G p.b p.child).support:=by
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨raw,order,(PMF.mem_support_bind_iff _ _ _).mpr ⟨s.erase,live,?_⟩⟩
    rw [report_of_rows p.decoder];simp
  let a:=storedArrays p.decoder s.erase s.keys
  have keys (k)(hk:k∈s.keys):keyWidth k≤H+2*p.b+2:=a.actual_key_width p.base H G fits p.child archived k
    ((a.key_mem k).mpr (List.mem_toFinset.mpr hk))
  have count:s.keys.length≤routedLimit p.b n:=by
    have shape:=shape_law (rules n p.b) p.child.core.start (step p.child) raw s.erase live
    have bound:s.erase.layout.keys.card≤routedLimit p.b n:=shape ▸ prefix_count hn p.base raw
    exact (List.toFinset_card_of_nodup s.once) ▸ bound
  have rows:=(read_reports p.source p.finalReader p.ids s raw room live H keys count).1.trans
    (actual_tables p.source p.ids p.base hn G raw src s live).1
  exact ⟨live,archived,rows,seen_rows_fit p.base p.resident p.scan p.ids p.storage c xs z visited,fits⟩

end MatchingPTAS.WeightBlocks.StreamingProgram
#print axioms MatchingPTAS.WeightBlocks.StreamingProgram.seen_register_inputs
