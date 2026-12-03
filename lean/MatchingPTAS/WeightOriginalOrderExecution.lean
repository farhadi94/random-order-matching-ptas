import MatchingPTAS.WeightOriginalInputRun
import MatchingPTAS.WeightOriginalRouter

/-! A state-only final routine can be verified on the routed records.
Normalizing their binary representations on arrival preserves its output
law. The saved state is included in peak space while finalization runs. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank
variable {n b v : ℕ} {A : Labeled n} {D : ChildArrayDecoder A}

def finishOriginalWords (hb : 1<b) (r : ResidentPlan D) (sc : ResidentScan r) (ids : n≤2^v) (B S : ℕ) (c : ChildReader A)
    (last : OrderedDirectory b A.core.State × List (Record n) → MeteredChild (Finset (Edge n))) :=
  finishInput (orderedOriginal hb r c.resident c.start c.step) v (startOriginal B)
    (scanDispatch hb r sc ids B S c.resident c.start c.step) last

theorem one_original_order (hb : 1<b) (hn : 0<n) (r : ResidentPlan D) (sc : ResidentScan r) (ids : n≤2^v)
    (G : GraphInput n) (encode : Record n → InputFraction n) (B S W : ℕ)
    (width : ∀x∈G.records,(encode x).width≤B) (value : ∀x∈G.records,(encode x).record=x)
    (c : ChildReader A) (funded : RoutedChild (b:=b) A c.resident c.start c.step S W S)
    (valid : AlwaysMatching A) (xs : List (Record n)) (ord : xs∈G.uniformOrder.support)
    (last : OrderedDirectory b A.core.State × List (Record n) → MeteredChild (Finset (Edge n)))
    (eofWork eofPeak : ℕ)
    (cost : ∀z∈(originalRun hb r ids B S c.resident c.start c.step xs).support,
      (last z.value).value=originalReturn D ids z ∧ (last z.value).work≤eofWork ∧ (last z.value).peak≤eofPeak) :
    let m:=routedLimit b n*r.limit
    let charge:=gatherLimit b n v sc.headers m
    let saved:=originalResident b B n S v m
    let run:=finishOriginalWords hb r sc ids B S c last (xs.map encode)
    let M:=originalRouter hb r
    run.map MeteredChild.value=(M.read M.start xs).bind M.finish ∧
    ∀z∈run.support,z.work≤xs.length*(inputWork B v+(originalArrival b B n W v m+charge))+eofWork ∧
      z.peak≤max (saved+(13*B+5+2*v)+(originalPeak b B n S S v m+charge+gatherUnit b v)) (saved+eofPeak) := by
  intro m charge saved run M
  have perm:=(G.uniformOrder_support xs).mp ord
  have source (x) (h:x∈xs) : x∈G.records:=Finset.mem_toList.mp (perm.mem_iff.mp h)
  have fits (x) (hx:x∈G.records) : recordBound B x:=value x hx ▸ (encode x).fits B (width x hx)
  have length : xs.length≤n*n:=perm.length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  have inputWidth (a) (ha:a∈xs.map encode) : a.width≤B:=by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    exact width x (source x hx)
  have same : (xs.map encode).map InputFraction.record=xs:=by
    rw [List.map_map]
    conv_rhs => rw [←List.map_id xs]
    exact List.map_congr_left (fun x h=>value x (source x h))
  let O:=orderedOriginal hb r c.resident c.start c.step
  let p:=originalRun hb r ids B S c.resident c.start c.step xs
  have marginal : p.map MeteredChild.value=O.read O.start xs:=
    (original_run hb hn r ids G B fits c.resident c.start c.step S W S funded xs source length).1
  have measured:=read_original_words hb hn r sc ids B S W S G fits c funded (xs.map encode)
    inputWidth (same.symm ▸ source) (by simpa using length)
  have charges (s) (hs:s∈(O.read O.start ((xs.map encode).map InputFraction.record)).support) :
      (last s).work≤eofWork ∧ (last s).peak≤eofPeak:=by
    rw [same,←marginal] at hs
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hs
    exact (cost z hz).2
  have done:=finish_input_resources O v (startOriginal B) (scanDispatch hb r sc ids B S c.resident c.start c.step) last
    (xs.map encode) saved ((xs.map encode).length*(inputWork B v+(originalArrival b B n W v m+charge)))
    (saved+(13*B+5+2*v)+(originalPeak b B n S S v m+charge+gatherUnit b v)) eofWork eofPeak measured.1 measured.2 charges
  constructor
  · apply done.1.trans
    rw [same,←marginal,PMF.map_comp]
    apply Eq.trans _ (original_completion hb hn r ids G B fits c.resident c.start c.step S W S funded valid xs ord).1
    change p.map (fun z=>(last z.value).value)=p.map (originalReturn D ids)
    simp only [←PMF.bind_pure_comp]
    apply on_support_public
    intro z hz
    exact congrArg PMF.pure (cost z hz).1
  · simpa only [run,finishOriginalWords,O,List.length_map] using done.2

end MatchingPTAS.WeightBlocks
