import MatchingPTAS.WeightRouterEOFSort
import MatchingPTAS.WeightRouterEOFRows
import MatchingPTAS.WeightRouterEOFBands

namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial
variable {b n : ℕ}

def sortKeys (ids : List (Key b)) (i:Fin b) :=
  (keyOrder ids i).result

def keyTags (k:Key b) (rows:List (Record n)) := rows.map (fun x=>(x.edge,k.2))

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

def tags (i:Fin b) := (sortKeys a.keys i).flatMap (fun k=>keyTags k (a.children k))

theorem sort_key_perm (i : Fin b) : (sortKeys a.keys i).Perm ((u.keys.filter (fun k=>k.1=i)).toList) := by
  have info:=key_order a.keys i (a.keys.toFinset.sup keyWidth) (fun k h=>Finset.le_sup (f:=keyWidth) (List.mem_toFinset.mpr h))
  apply info.1.trans
  apply (List.perm_ext_iff_of_nodup (a.unique.filter _) (nodup_toList _)).mpr
  intro k
  simp only [List.mem_filter,decide_eq_true_eq,mem_toList,mem_filter]
  exact and_congr_left (fun _=>a.key_mem _)

theorem private_tags (i:Fin b) : (a.tags i).Perm (tagged u.keys (lookup u) i) := by
  let ls:=sortKeys a.keys i
  let labels:=fun k:Key b=>keyTags k ((lookup u k).toList)
  have each (ks:List (Key b)) : (ks.flatMap (fun k=>keyTags k (a.children k))).Perm (ks.flatMap labels):=by
    induction ks with
    | nil=>rfl
    | cons k more ih=>exact ((a.child_perm k).map _).append ih
  exact (each ls).trans (((a.sort_key_perm i).flatMap_right labels).trans (List.mergeSort_perm _ _).symm)

theorem tag_order (i:Fin b) : (a.tags i).Pairwise (fun x y=>x.2≤y.2) := by
  have ordered : (sortKeys a.keys i).Pairwise (fun x y=>x.2≤y.2):=by
    exact (key_order a.keys i (a.keys.toFinset.sup keyWidth) (fun k h=>Finset.le_sup (f:=keyWidth) (List.mem_toFinset.mpr h))).2.1
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    apply List.pairwise_map.mpr
    exact List.pairwise_of_forall (fun _ _=>le_rfl)
  · apply ordered.imp
    intro k l h x hx y hy
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hx
    obtain ⟨r,_,rfl⟩:=List.mem_map.mp hy
    exact h

theorem one_band (rows:Key b→List (Record n)) (ks:List (Key b)) (i:Fin b) (j:ℤ)
    (once:ks.Nodup) (same:∀k∈ks,k.1=i) :
    WeightMerge.bandAt j (ks.flatMap (fun k=>keyTags k (rows k))) =
      if (i,j)∈ks then keyTags (i,j) (rows (i,j)) else [] := by
  induction ks with
  | nil=>simp [WeightMerge.bandAt]
  | cons k ks ih=>
    obtain ⟨fresh,unique⟩:=List.nodup_cons.mp once
    have tail:=ih unique (fun l m=>same l (List.mem_cons_of_mem _ m))
    have first : k.1=i:=same k List.mem_cons_self
    by_cases isK:k.2=j
    · have eq:k=(i,j):=Prod.ext first isK
      subst k
      simp only [WeightMerge.bandAt,List.flatMap_cons,List.filter_append] at tail ⊢
      rw [tail,if_neg fresh,if_pos List.mem_cons_self,List.append_nil]
      apply List.filter_eq_self.mpr
      intro p inMap
      obtain ⟨r,hr,rfl⟩:=List.mem_map.mp inMap
      simp
    · have diff : (i,j)≠k:=fun h=>isK (congrArg Prod.snd h.symm)
      have none : WeightMerge.bandAt j (keyTags k (rows k))=[]:=by
        apply List.filter_eq_nil_iff.mpr
        intro p mem
        obtain ⟨r,_,rfl⟩:=List.mem_map.mp mem
        simpa using isK
      simp only [WeightMerge.bandAt,List.flatMap_cons,List.filter_append] at none tail ⊢
      simp [none,tail,List.mem_cons,diff]

theorem physical_greedy (G:GraphInput n) (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support)
    (i:Fin b) (ids:n≤2^v) :
    let list:=(a.tags i).map Prod.fst
    let z:=greedyScan ids list
    z.result.toFinset=WeightMerge.greedy WeightModel.ends (edgeList u.keys (lookup u) i) ∧
    z.gates≤list.length^2*(12*v+4) := by
  intro xs z
  have mate:=a.private_tags i
  have ord:(tagged u.keys (lookup u) i).Pairwise (fun x y=>x.2≤y.2):=by
    apply (List.pairwise_mergeSort (le:=fun x y:Edge n×ℤ=>decide (x.2≤y.2)) (by intro a z c h₁ h₂;simpa using (of_decide_eq_true h₁).trans (of_decide_eq_true h₂)) (by intro a z;simp [le_total]) _).imp
    exact fun h=>of_decide_eq_true h
  apply And.intro _ (greedy_scan ids xs).2.2
  apply (greedy_scan ids xs).1.trans
  apply WeightMerge.sorted_report_greedy _ _ _ mate (a.tag_order _) ord
  intro j bs
  have perm:=a.sort_key_perm i
  have band:=one_band a.children (sortKeys a.keys i) i j
    (perm.nodup_iff.mpr (nodup_toList _)) (fun k hk=>(mem_filter.mp (mem_toList.mp (perm.mem_iff.mp hk))).2)
  change WeightMerge.bandAt j (a.tags i)=_ at band
  dsimp only [bs]
  rw [band]
  split
  · simpa [keyTags,List.map_map,Function.comp_def] using a.child_facts G A matching seen (i,j)
  · simp [WeightMerge.IsMatching]

end ReportArrays
end MatchingPTAS.WeightBlocks
