import MatchingPTAS.WeightRouterEOFRows
import MatchingPTAS.WeightPhysicalEnumeration

/-! The physical key order can drive the terminal independent calls.
Projecting the concrete child arrays to their sets yields exactly the
packet law. Each supported array family provides a report table with
its actual order at both levels. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset WeightSparseBank UnknownLength
variable {n b : ℕ}

private theorem family_map {j : ℕ} {α β : Type} (μ : Fin j→PMF α) (f : α→β) :
    (drawFamily (fun _=>α) μ).map (fun x i=>f (x i))=drawFamily (fun _=>β) (fun i=>(μ i).map f) := by
  induction j with
  | zero=>
    simp only [drawFamily,PMF.pure_map]
    congr 1
    funext i;exact i.elim0
  | succ j ih=>
    rw [drawFamily,PMF.map_bind,drawFamily,PMF.bind_map]
    congr 1
    funext x
    simp only [Function.comp_apply]
    rw [PMF.map_comp,←ih (fun i:Fin j=>μ i.succ),PMF.map_comp]
    congr 1
    funext ys i
    exact Fin.cases rfl (fun _=>rfl) i

private theorem map_indexed {κ α β : Type} [DecidableEq κ] (S : Finset κ) {j:ℕ} (index:S≃Fin j)
    (μ:S→PMF α) (f:α→β) :
    (drawByIndex S index μ).map (fun z i=>f (z i)) = drawByIndex S index (fun i=>(μ i).map f) := by
  unfold drawByIndex
  rw [PMF.map_comp,←family_map _ f,PMF.map_comp]
  rfl

def packetOfRows (K:Finset (Key b)) (rows:K→List (Record n)) : Packet b n:=⟨K,fun k=>(rows k).toFinset⟩

def tableOfRows (keys:List (Key b)) (K:Finset (Key b)) (same:keys.toFinset=K) (rows:K→List (Record n)) :=
  keys.attach.map (fun i=>(i.val,rows ⟨i.val,same ▸ List.mem_toFinset.mpr i.property⟩))

def heldIndex (keys:List (Key b)) (K:Finset (Key b)) (same:keys.toFinset=K) (once:keys.Nodup) : K≃Fin keys.length :=
  (Equiv.subtypeEquivRight (fun _=>same ▸ List.mem_toFinset)).trans (List.Nodup.getEquiv keys once).symm

theorem physical_reports (A:Labeled n) (s:State (Key b) A.core.State) (keys:List (Key b))
    (same:keys.toFinset=s.layout.keys) (once:keys.Nodup)
    (lists:A.core.State→PMF (List (Record n))) (observe:∀t,(lists t).map List.toFinset=A.finish t)
    (unique:∀t,∀ls∈(lists t).support,ls.Nodup) :
    let K:=s.layout.keys
    let index:=heldIndex keys K same once
    let μ:=drawByIndex K index (fun i=>lists (s.values i))
    μ.map (packetOfRows K)=report A s ∧
      ∀z∈μ.support,∃a:ReportArrays (packetOfRows K z),a.table=tableOfRows keys K same z := by
  intro K index μ
  have physical {σ:Type} (p:K→PMF σ) : drawByIndex K index p=drawOn K p:=by
    ext x
    exact (indexed_atom K index p x).trans (indexed_atom K (Fintype.equivFin _) p x).symm
  constructor
  · have proj:μ.map (fun t i=>(t i).toFinset)=drawOn K (fun i=>A.finish (s.values i)):=by
      rw [show μ.map _=_ from map_indexed K index (fun i=>lists (s.values i)) List.toFinset]
      simp_rw [observe]
      exact physical _
    unfold report
    rw [←proj,PMF.map_comp]
    rfl
  · intro z ok
    let rows:=tableOfRows keys K same z
    have one (i:K):(z i).Nodup:=by
      have yes:z∈(drawOn K (fun i=>lists (s.values i))).support:=(physical _ ▸ ok)
      have law : (drawOn K (fun i=>lists (s.values i))).map (fun a=>a i)=lists (s.values i):=
        (drawOn_coord K (fun i=>lists (s.values i)) i PMF.pure).trans (PMF.bind_pure _)
      exact unique _ _ (law ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨z,yes,rfl⟩)
    have ids: rows.map Prod.fst=keys:=by simpa only [rows,tableOfRows,List.map_map,Function.comp_def] using List.attach_map_subtype_val keys
    refine ⟨⟨rows,ids ▸ once,ids ▸ same,?_⟩,rfl⟩
    intro p hp
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
    have seen : i.val∈K:=by change i.val∈s.layout.keys;rw [←same];exact List.mem_toFinset.mpr i.property
    change (z ⟨i.val,seen⟩).Perm (lookup (packetOfRows K z) i.val).toList
    unfold lookup
    change (z ⟨i.val,seen⟩).Perm ((if h:i.val∈K then (z ⟨i.val,h⟩).toFinset else ∅).toList)
    rw [dif_pos seen]
    exact List.perm_of_nodup_nodup_toFinset_eq (one _) (nodup_toList _) (by simp)

end MatchingPTAS.WeightBlocks
