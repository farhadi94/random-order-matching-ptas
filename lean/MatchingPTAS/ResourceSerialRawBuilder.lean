import MatchingPTAS.ResourceSerialMobBuilder
import MatchingPTAS.ResourceSerialTemplateVisits

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def partCost (D v p:ℕ) :=
  (maskCost D v+2^D*(0+1))+(2*D)^2*(9*v)+(2*D)*(fieldCost D v p+1)+1

def rawPart {n v} (ids:n≤2^v) (D p:ℕ) (pol:ℕ→ℚ) (f:Finset (Edge n)→Bool)
    (xs rs:List (Edge n)) :=
  let mob:=mobBuild ids rs (fun sub=>⟨.lit (if f sub.toFinset then 1 else 0),0⟩)
  let ends:=endpointRows ids rs
  let degree:=fun x=>let t:=degreeLiteral ids D p pol xs x
     WithGates.mk (QFormula.lit (pol t.result.1)) t.gates
  let prod:=metaFold false degree ends.result
  WithGates.mk (QFormula.mul mob.result prod.result) (mob.gates+ends.gates+prod.gates+1)

theorem raw_part {n v} (ids:n≤2^v) (D p:ℕ) (pol:ℕ→ℚ) (f:Finset (Edge n)→Bool)
    (xs rs:List (Edge n)) (nx:xs.Nodup) (nr:rs.Nodup) (xD:xs.length≤D) (rD:rs.length≤D) :
    let q:=rs.toFinset;let act:=rawPart ids D p pol f xs rs
    act.result=.mul (mobRows q (fun t=>.lit (if f t then 1 else 0)))
       ((verticesEnum (coveredVertices q)).prod (fun x=>.lit (pol (localDegree xs.toFinset x)))) ∧
    act.gates≤partCost D v p:=by
  intro q act
  let child:=fun sub:List (Edge n)=>WithGates.mk (QFormula.lit (if f sub.toFinset then 1 else 0)) 0
  let degree:=fun x=>let t:=degreeLiteral ids D p pol xs x
     WithGates.mk (QFormula.lit (pol t.result.1)) t.gates
  obtain ⟨m,mc⟩:=mob_build ids rs D 0 nr rD child (fun t=>.lit (if f t then 1 else 0)) (fun _ _=>⟨rfl,le_rfl⟩)
  obtain ⟨ends,ec⟩:=endpoint_rows ids rs
  have cnt:(endpointRows ids rs).result.length≤2*D:=by
    rw [ends,EnumRows.len];exact (card_coveredVertices_le _).trans (Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans rD))
  have de (x:Fin n):(degreeLiteral ids D p pol xs x).result.1=localDegree xs.toFinset x:=(degree_literal ids D p pol xs x nx xD).1
  have w:=meta_fold false degree (endpointRows ids rs).result (fieldCost D v p) (fun x _=>(degree_literal ids D p pol xs x nx xD).2.2)
  constructor
  · apply congrArg₂ QFormula.mul m
    simp only [metaFold,EnumRows.prod,List.map_map,Function.comp_def,de,ends,q,Bool.false_eq_true,↓reduceIte]
  · apply Nat.add_le_add_right
    exact Nat.add_le_add (Nat.add_le_add mc (ec.trans (by gcongr))) (w.trans (Nat.mul_le_mul_right _ cnt))

def rawBuild {n v} (ids:n≤2^v) (D p K:ℕ) (pol:ℕ→ℚ) (f:Finset (Edge n)→Bool) (xs:List (Edge n)) :=
  let ms:=orderedMasks ids xs
  let rs:=ms.result.filter (fun q=>decide (q.length≤K))
  let sum:=metaFold true (rawPart ids D p pol f xs) rs
  WithGates.mk sum.result (ms.gates+sum.gates)
def rawBuildCost (D v p:ℕ):=maskCost D v+2^D*(partCost D v p+1)

theorem raw_build {n v} (ids:n≤2^v) (D p K:ℕ) (pol:ℕ→ℚ) (f:Finset (Edge n)→Bool)
    (xs:List (Edge n)) (nd:xs.Nodup) (leD:xs.length≤D) :
    (rawBuild ids D p K pol f xs).result=rawRows pol f K xs.toFinset ∧
      (rawBuild ids D p K pol f xs).gates≤rawBuildCost D v p:=by
  let ms:=(orderedMasks ids xs).result;let rs:=ms.filter (fun q=>decide (q.length≤K))
  have ⟨order,rows,count,budget⟩:=ordered_masks ids xs D nd leD
  let F:=fun q:Finset (Edge n)=>QFormula.mul (mobRows q (fun t=>.lit (if f t then 1 else 0)))
    ((verticesEnum (coveredVertices q)).prod (fun x=>.lit (pol (localDegree xs.toFinset x))))
  have good q (mem:q∈rs) :=raw_part ids D p pol f xs q nd (rows q (List.mem_filter.mp mem).1).1 leD (rows q (List.mem_filter.mp mem).1).2.1
  have filters : rs.map List.toFinset=(supports xs.toFinset).filter (fun q=>decide (q.card≤K)):=mask_filter ids D K xs nd leD
  have work:=meta_fold true (rawPart ids D p pol f xs) rs (partCost D v p) (fun q mem=>(good q mem).2)
  constructor
  · change foldSum ((rs.map _).map WithGates.result)=foldSum ((((subsets xs.toFinset).keep (fun q=>q.card≤K)).rows).map F)
    rw [show ((subsets xs.toFinset).keep (fun q=>q.card≤K)).rows=rs.map List.toFinset from filters.symm]
    simp only [List.map_map];congr 1
    apply List.map_congr_left;intro q hq;exact (good q hq).1
  · exact Nat.add_le_add budget (work.trans (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans count)))
end MatchingPTAS.Resources.Serial
