import MatchingPTAS.ResourceSerialTemplateFields

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

/-- The signs, subset-size tests and order of masks are prescribed by
the positions in an already sorted input list. Only the indicated
endpoint words have to be copied when its concrete labels arrive. -/
theorem mask_layout {A:Type} (xs:List A) :
    xs.sublists=(List.finRange xs.length).sublists.map (List.map xs.get):=by
  rw [←List.sublists_map]
  congr 1
  exact (List.ofFn_get xs).symm.trans (by simp [List.ofFn_eq_map])

def metaFold {A:Type} (sum:Bool) (f:A→WithGates QFormula) (xs:List A) :=
  let terms:=xs.map f
  WithGates.mk ((if sum then foldSum else foldProd) (terms.map WithGates.result)) ((terms.map WithGates.gates).sum+xs.length)

theorem meta_fold {A:Type} (sum:Bool) (f:A→WithGates QFormula) (xs:List A) (H:ℕ) (h:∀x∈xs,(f x).gates≤H) :
    (metaFold sum f xs).gates≤xs.length*(H+1):=by
  have work:=sums_le xs (fun x=>(f x).gates) H h
  simpa only [metaFold,List.map_map,Function.comp_def,Nat.mul_add,Nat.mul_one] using Nat.add_le_add_right work xs.length

def mobBuild {n v} (ids:n≤2^v) (xs:List (Edge n)) (child:List (Edge n)→WithGates QFormula) :=
  let masks:=orderedMasks ids xs
  let term:=fun rs:List (Edge n)=>let act:=child rs
     WithGates.mk (QFormula.mul (.lit ((-1:ℚ)^(xs.length-rs.length))) act.result) act.gates
  let formed:=metaFold true term masks.result
  WithGates.mk formed.result (masks.gates+formed.gates)

theorem mob_build {n v} (ids:n≤2^v) (xs:List (Edge n)) (D H:ℕ) (nd:xs.Nodup) (length:xs.length≤D)
    (child:List (Edge n)→WithGates QFormula) (f:Finset (Edge n)→QFormula)
    (correct:∀rs∈(orderedMasks ids xs).result,(child rs).result=f rs.toFinset ∧ (child rs).gates≤H) :
    (mobBuild ids xs child).result=mobRows xs.toFinset f ∧
    (mobBuild ids xs child).gates≤maskCost D v+2^D*(H+1):=by
  let ms:=(orderedMasks ids xs).result
  have ⟨order,rows,small,budget⟩:=ordered_masks ids xs D nd length
  let term:=fun rs:List (Edge n)=>let a:=child rs
     WithGates.mk (QFormula.mul (.lit ((-1:ℚ)^(xs.length-rs.length))) a.result) a.gates
  have cost:=meta_fold true term ms H (fun z mem=>(correct z mem).2)
  refine ⟨?_,Nat.add_le_add budget (cost.trans (Nat.mul_le_mul_right _ small))⟩
  change foldSum ((ms.map term).map WithGates.result)=foldSum ((supports xs.toFinset).map _)
  rw [←order]
  simp only [List.map_map];congr 1
  apply List.map_congr_left;intro rs hrs
  have h:=rows rs hrs
  have card:(xs.toFinset\rs.toFinset).card=xs.length-rs.length:=by
    rw [Finset.card_sdiff_of_subset h.2.2,List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup h.1]
  simp only [term,Function.comp_apply,(correct rs hrs).1,card]

end MatchingPTAS.Resources.Serial
