import MatchingPTAS.ResourceCompiledLaw
import MatchingPTAS.ResourceBitCost

/-! # Independent fair vertex colors with a fixed number of random bits -/
namespace MatchingPTAS.Resources

def setColor {b n : ℕ} (table : Vector (Finset (Fin n)) b) (j : Fin b×Fin n) (value : Bool) :=
  let old:=table[j.1.val]
  table.set j.1.val (if value then insert j.2 old else old.erase j.2)

def colorCells (b n : ℕ) : List (Fin b×Fin n) :=
  (List.finRange b).flatMap (fun j=>(List.finRange n).map (fun i=>(j,i)))

theorem colorCells_length (b n : ℕ) : (colorCells b n).length=b*n := by
  have size (js : List (Fin b)) :
      (js.flatMap (fun j=>(List.finRange n).map (fun i=>(j,i)))).length=js.length*n := by
    induction js with
    | nil=>simp
    | cons j js ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
        List.length_cons,ih,Nat.succ_mul];omega
  simpa [colorCells] using size (List.finRange b)

def publicColors (b n : ℕ) : CoinPlan (Vector (Finset (Fin n)) b) (b*n) :=
  let t:=stepTree (fun _ _=>(1/2:ℚ)) (fun j s a=>setColor s j a) (colorCells b n) (Vector.replicate b ∅)
  t.liftTo (colorCells_length b n).le

theorem public_color_law (b n : ℕ) :
    (publicColors b n).law=choiceLaw (fun _ _=>(1/2:ℚ)) (fun j s a=>setColor s j a)
      (colorCells b n) (.pure (Vector.replicate b ∅)) := by
  simp only [publicColors,CoinPlan.law_lift,step_tree_law]

theorem colorCells_unique (b n : ℕ) : (colorCells b n).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro j hj
    apply List.Nodup.map
    · intro x y h;exact congrArg Prod.snd h
    · exact List.nodup_finRange _
  · apply List.Pairwise.imp _ (List.nodup_finRange b)
    intro a b ne;intro p pa pb
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp pa
    obtain ⟨v,_,eq⟩:=List.mem_map.mp pb
    exact ne (congrArg Prod.fst eq).symm

theorem all_colorCells (j : Fin b×Fin n) : j∈colorCells b n := by
  simp [colorCells,List.mem_flatMap,List.mem_finRange]

end MatchingPTAS.Resources
