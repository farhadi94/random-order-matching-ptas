import MatchingPTAS.ResourceSerialRawBuilder
import MatchingPTAS.ResourceSerialTemplateVisits
import MatchingPTAS.ResourceSerialPaidTerm

namespace MatchingPTAS.Resources.Serial
open QFormula LocalPatterns

def templateCost (D v l:ℕ) :=
  let p:=(l+1)*tableSize D+1
  maskCost D v+(maskCost D v+2^D*(2*rawBuildCost D v p+1+1))

def formPhysical {n v} (ids:n≤2^v) (xs:List (Edge n)) (D l K:ℕ) (pol:ℕ→ℚ)
    (test:Finset (Edge n)→WithGates Bool) :=
  let ms:=orderedMasks ids xs
  let table:=queryTable test (ms.result.map List.toFinset)
  let pick:=fun q=>(cacheRead ids q table 0).result
  let p:=(l+1)*tableSize D+1
  let child:=fun rs=>let z:=rawBuild ids D p K pol pick rs
                     WithGates.mk (QFormula.mul z.result z.result) (2*z.gates+1)
  let computed:=mobBuild ids xs child
  WithGates.mk computed.result (ms.gates+computed.gates)

theorem form_physical {n v} (ids:n≤2^v) (xs:List (Edge n)) (D l K:ℕ) (pol:ℕ→ℚ)
    (test:Finset (Edge n)→WithGates Bool) (nd:xs.Nodup) (len:xs.length≤D):
    let form:=formPhysical ids xs D l K pol test
    form.result=(paidTermForm ids xs.toFinset K pol test).1 ∧ form.gates≤templateCost D v l:=by
  intro form
  obtain ⟨masks,rows,_,bound⟩:=ordered_masks ids xs D nd len
  let tab:=queryTable test ((orderedMasks ids xs).result.map List.toFinset)
  let f:=fun q=>(cacheRead ids q tab 0).result
  let p:=(l+1)*tableSize D+1
  let child:=fun rs=>let z:=rawBuild ids D p K pol f rs;WithGates.mk (QFormula.mul z.result z.result) (2*z.gates+1)
  let val_:=fun s=>QFormula.mul (rawRows pol f K s) (rawRows pol f K s)
  have ok rs (hit:rs∈(orderedMasks ids xs).result) :
      (child rs).result=val_ rs.toFinset ∧ (child rs).gates≤2*rawBuildCost D v p+1:=by
    obtain ⟨eq,cost⟩:=raw_build ids D p K pol f rs (rows rs hit).1 (rows rs hit).2.1
    exact ⟨congrArg₂ QFormula.mul eq eq,Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _⟩
  obtain ⟨vout,fee⟩:=mob_build ids xs D _ nd len child val_ ok
  refine ⟨vout.trans ?_,Nat.add_le_add bound fee⟩
  dsimp only [val_,f,tab];rw [masks];rfl

def templatePositionCost (D v l:ℕ):=D^2*(6*v)+templateCost D v l

def physicalTerm {n v w} (ids:n≤2^v) (xs:List (Edge n)) (D l K C j:ℕ) (pol:ℕ→ℚ)
    (test:Finset (Edge n)→WithGates Bool) (rate:Word w) :=
  let ys:=uniqueEdges ids xs
  let masks:=(orderedMasks ids ys.result).result.map List.toFinset
  let tab:=queryTable test masks
  let visits:=physicalVisits ids K ys.result
  let scans:=(visits.map (fun q=>(cacheRead ids q tab 0).gates)).sum
  let p:=(l+1)*tableSize D+1
  let form:=formPhysical ids ys.result D l K pol test
  let g:=formulaBits p form.result
  let z:=scaledCircuit C j g.result rate
  WithGates.mk z.result (((queryWork test masks+g.gates+z.gates)+scans)+
    (ys.gates+form.gates))

theorem physical_term {n v w} (ids:n≤2^v) (xs:List (Edge n)) (D l K C j:ℕ) (pol:ℕ→ℚ)
    (test:Finset (Edge n)→WithGates Bool) (rate:Word w) (len:xs.length≤D):
    let run:=physicalTerm ids xs D l K C j pol test rate
    let old:=cachedTerm ids pol test K D l C j xs.toFinset rate
    run.result=old.result ∧ run.gates≤old.gates+templatePositionCost D v l:=by
  intro run old;let ys:=uniqueEdges ids xs
  obtain ⟨du,fee⟩:=unique_edges ids xs
  have nd:ys.result.Nodup:=by rw [show ys.result=xs.dedup from du];exact List.nodup_dedup _
  have size:ys.result.length≤D:=by rw [show ys.result=xs.dedup from du];exact (List.dedup_sublist _).length_le.trans len
  obtain ⟨eq,form⟩:=form_physical ids ys.result D l K pol test nd size
  have same:ys.result.toFinset=xs.toFinset:=by rw [show ys.result=xs.dedup from du];ext;simp
  rw [same] at eq
  have extra:ys.gates+(formPhysical ids ys.result D l K pol test).gates≤templatePositionCost D v l:=
    Nat.add_le_add (fee.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len 2))) form
  have masks:=(ordered_masks ids ys.result D nd size).1
  have visits:=physical_visits ids D K ys.result nd size
  rw [same] at masks visits
  dsimp only [run,old,physicalTerm,cachedTerm];unfold ys at eq extra masks visits
  rw [eq,masks,visits];exact ⟨rfl,Nat.add_le_add_left extra _⟩
end MatchingPTAS.Resources.Serial
