import MatchingPTAS.WeightDecoded
import MatchingPTAS.WeightLiveBank

/-! The greedy merge reads stored integer block tags. A final scan compares
the resulting matchings using only their reported lower weights. -/
namespace MatchingPTAS.WeightBlocks
open Finset
variable {n b : ℕ}

noncomputable def tagged (K : Finset (Key b)) (out : Key b → Finset (Record n)) (i : Fin b) : List (Edge n × ℤ) :=
  ((K.filter (fun k => k.1=i)).toList.flatMap (fun k => (out k).toList.map (fun x => (x.edge,k.2)))).mergeSort
    (fun a z => decide (a.2 ≤ z.2))

noncomputable def edgeList (K : Finset (Key b)) (out : Key b → Finset (Record n)) (i : Fin b) :=
  (tagged K out i).map Prod.fst

theorem tag_mem (K : Finset (Key b)) (out : Key b → Finset (Record n)) (i : Fin b) (p : Edge n × ℤ) :
    p ∈ tagged K out i ↔ ∃ k ∈ K, k.1=i ∧ ∃ x ∈ out k, (x.edge,k.2)=p := by
  simp only [tagged,List.mem_mergeSort,List.mem_flatMap,List.mem_map,Finset.mem_toList,mem_filter]
  constructor
  · rintro ⟨k,⟨hk,hi⟩,x,hx,eq⟩; exact ⟨k,hk,hi,x,hx,eq⟩
  · rintro ⟨k,hk,hi,x,hx,eq⟩; exact ⟨k,⟨hk,hi⟩,x,hx,eq⟩

theorem sorted_merge (w : Edge n → ℚ) (i : Fin b) (K : Finset (Key b)) (out : Key b → Finset (Record n))
    (tags : ∀ k ∈ K, ∀ x ∈ out k, WeightModel.blockId b k.1 w x.edge=k.2) :
    WeightModel.merge b i w (edgeList K out i)=WeightMerge.greedy WeightModel.ends (edgeList K out i) := by
  let p := tagged K out i
  have ids {a : Edge n × ℤ} (ha : a ∈ p) : WeightModel.blockId b i w a.1=a.2 := by
    obtain ⟨k,hk,hi,x,hx,rfl⟩ := (tag_mem K out i a).mp ha
    exact hi ▸ tags k hk x hx
  have pair : p.Pairwise (fun a z => a.2≤z.2) := by
    have h := List.pairwise_mergeSort (le:=fun (a z : Edge n × ℤ) => decide (a.2≤z.2))
      (by intro a z c h h'; simpa using (of_decide_eq_true h).trans (of_decide_eq_true h'))
      (by intro a z; simp [le_total])
      (((K.filter (fun k => k.1=i)).toList.flatMap (fun k => (out k).toList.map (fun x => (x.edge,k.2)))))
    simpa only [p,tagged,decide_eq_true_eq] using h
  have physical : (edgeList K out i).Pairwise (fun a z => WeightModel.blockId b i w a ≤ WeightModel.blockId b i w z) :=
    List.pairwise_map.mpr (pair.imp_of_mem (fun ha hz h => by simpa [ids ha,ids hz] using h))
  unfold WeightModel.merge
  congr 1
  apply List.mergeSort_of_pairwise
  apply physical.imp
  intro a z h
  apply decide_eq_true
  exact Int.toNat_le_toNat (sub_le_sub_right h _)

end MatchingPTAS.WeightBlocks
