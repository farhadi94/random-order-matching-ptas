import MatchingPTAS.ResourceSerialTemplateFields
import MatchingPTAS.ResourceSerialCacheVisits

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

/-- The literal sequence of Boolean cache probes on the sorted physical
submasks of an edge tuple, with repetitions preserved. -/
def physicalInnerVisits {n v} (ids:n≤2^v) (K:ℕ) (xs:List (Edge n)) :=
  ((orderedMasks ids xs).result.filter (fun rs=>decide (rs.length≤K))).flatMap
    (fun rs=>(orderedMasks ids rs).result.map List.toFinset)

def physicalVisits {n v} (ids:n≤2^v) (K:ℕ) (xs:List (Edge n)) :=
  (orderedMasks ids xs).result.flatMap (fun rs=>physicalInnerVisits ids K rs++physicalInnerVisits ids K rs)

theorem mask_filter {n v} (ids:n≤2^v) (D K:ℕ) (xs:List (Edge n)) (nd:xs.Nodup) (sz:xs.length≤D) :
    (((orderedMasks ids xs).result.filter (fun rs=>decide (rs.length≤K))).map List.toFinset)=
    (supports xs.toFinset).filter (fun rs=>decide (rs.card≤K)):=by
  obtain ⟨order,rows,_,_⟩:=ordered_masks ids xs D nd sz
  rw [←order,List.filter_map]
  apply congrArg (List.map List.toFinset)
  apply List.filter_congr;intro q hq
  simp [List.toFinset_card_of_nodup (rows q hq).1,Function.comp_def]

theorem physical_inner_visits {n v} (ids:n≤2^v) (D K:ℕ) (xs:List (Edge n)) (nd:xs.Nodup) (sz:xs.length≤D):
    physicalInnerVisits ids K xs=innerVisits K xs.toFinset:=by
  obtain ⟨_,rows,_,_⟩:=ordered_masks ids xs D nd sz
  unfold physicalInnerVisits innerVisits
  rw [←mask_filter ids D K xs nd sz,List.flatMap_map]
  apply List.flatMap_congr;intro q hq
  have row:=rows q (List.mem_filter.mp hq).1
  exact (ordered_masks ids q D row.1 row.2.1).1

theorem physical_visits {n v} (ids:n≤2^v) (D K:ℕ) (xs:List (Edge n)) (nd:xs.Nodup) (sz:xs.length≤D):
    physicalVisits ids K xs=coefficientVisits K xs.toFinset:=by
  obtain ⟨order,rows,_,_⟩:=ordered_masks ids xs D nd sz
  unfold physicalVisits coefficientVisits;rw [←order,List.flatMap_map]
  apply List.flatMap_congr;intro q hq
  have row:=rows q hq;have eq:=physical_inner_visits ids D K q row.1 row.2.1
  exact congrArg₂ List.append eq eq
end MatchingPTAS.Resources.Serial
