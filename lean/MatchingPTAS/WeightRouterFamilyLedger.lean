import MatchingPTAS.ResourceFamilyLedger
import MatchingPTAS.WeightPhysicalEnumeration
import MatchingPTAS.WeightRouterTables

/-! Update weight-block children in physical key order. The values have
the same joint law as the sparse bank. A completed child occupies only
its resident state while later children use their temporary registers. -/
noncomputable section
namespace MatchingPTAS.WeightSparseBank
open UnknownLength

def rowIndex {κ : Type} [DecidableEq κ] (rows : List κ) (once : rows.Nodup) :
    rows.toFinset≃Fin rows.length :=
  (Equiv.subtypeEquivRight (fun _=>List.mem_toFinset)).trans (List.Nodup.getEquiv rows once).symm

def meteredOn {κ σ : Type} [DecidableEq κ] (rows : List κ) (once : rows.Nodup)
    (law : rows.toFinset→PMF (MeteredChild σ)) : PMF (MeteredChild (rows.toFinset→σ)) :=
  let e:=rowIndex rows once
  (runChildFamily (fun _ : Fin rows.length=>σ) (fun i=>law (e.symm i))).map
    (fun s=>⟨fun k=>s.value (e k),s.stored,s.work,s.peak⟩)

theorem metered_on_law {κ σ : Type} [DecidableEq κ] (rows : List κ) (once : rows.Nodup)
    (law : rows.toFinset→PMF (MeteredChild σ)) :
    (meteredOn rows once law).map MeteredChild.value=drawOn rows.toFinset (fun k=>(law k).map MeteredChild.value) := by
  let e:=rowIndex rows once
  let p:=fun i : Fin rows.length=>law (e.symm i)
  let V:=fun _ : Fin rows.length=>σ
  have finish:=draw_physical_order rows once (fun k=>(law k).map MeteredChild.value)
  apply Eq.trans _ finish
  change (meteredOn rows once law).map MeteredChild.value=
    (drawFamily V (fun i=>(p i).map MeteredChild.value)).map (fun s k=>s (e k))
  rw [←child_family_law V p,PMF.map_comp]
  simp only [meteredOn,PMF.map_comp]
  rfl

theorem metered_on_resources {κ σ : Type} [DecidableEq κ] (rows : List κ) (once : rows.Nodup)
    (law : rows.toFinset→PMF (MeteredChild σ)) (S W P : ℕ)
    (bound : ∀i,∀a∈(law i).support,a.stored≤S ∧ a.work≤W ∧ a.peak≤P) :
    ∀z∈(meteredOn rows once law).support,
      z.stored≤rows.length*S ∧ z.work≤rows.length*W ∧ z.peak≤rows.length*S+P := by
  let e:=rowIndex rows once
  let V:=fun _ : Fin rows.length=>σ
  let p:=fun i : Fin rows.length=>law (e.symm i)
  intro z hz
  obtain ⟨r,hr,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
  exact child_family_resources V p S W P (fun i=>bound (e.symm i)) r hr

end MatchingPTAS.WeightSparseBank
