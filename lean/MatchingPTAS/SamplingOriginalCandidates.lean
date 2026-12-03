import MatchingPTAS.SamplingTapePrefix
import MatchingPTAS.SamplingReferenceLedger
import Mathlib.Data.List.FinRange

/-! The unexposed candidate list and the optimal comparison selected using
only the initial marker sample. -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration EndpointSample LocalPatterns
open scoped Classical

structure Labels (n m u v : ℕ) where
  marker : Fin u ↪ Edge n
  candidate : Fin v ↪ Edge n
  separate : ∀ i j,marker i≠candidate j
  code : Edge n ↪ Fin m

namespace Labels
variable {n m u v : ℕ} (e : Labels n m u v)
def J := univ.map e.candidate
def H (z : Fin u→Bool) := remaining e.marker z
def unread (y : Fin v→Bool) := ((List.finRange v).filter (fun j=>!(y j))).map e.candidate
def coords (P : Finset (Edge n)) := univ.filter (fun j : Fin v=>e.candidate j∈P)
def F (R d : ℕ) (z : Fin u→Bool) (rule : Fin n→Finset (Edge n)→ℚ) :=
  univ.filter (fun w=>answer R d (e.H z) w (rule w)=1)
def comp (R d : ℕ) (z : Fin u→Bool) (rule : Fin n→Finset (Edge n)→ℚ) :=
  optimumMatching (internalEdges e.J (e.F R d z rule)) (fun _=>1)

theorem unread_simple (y : Fin v→Bool) : (e.unread y).Nodup :=
  ((List.nodup_finRange v).filter _).map e.candidate.injective

theorem mem_unread (y : Fin v→Bool) (f : Edge n) :
    f∈(e.unread y).toFinset ↔ ∃ j, y j=false ∧ e.candidate j=f := by simp [unread]

theorem unread_sub (y : Fin v→Bool) : (e.unread y).toFinset⊆e.J := by
  intro f h; obtain ⟨j,_,rfl⟩ := (e.mem_unread y f).mp h
  exact mem_map.mpr ⟨j,mem_univ _,rfl⟩

theorem separate_unread (y : Fin v→Bool) (z : Fin u→Bool) : Disjoint (e.H z) (e.unread y).toFinset := by
  apply Finset.disjoint_left.mpr
  intro f h g
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp h).1
  obtain ⟨j,_,hj⟩ := (e.mem_unread y f).mp g
  exact e.separate i j (hi.trans hj.symm)

theorem coords_exact (P : Finset (Edge n)) (sub : P⊆e.J) : (e.coords P).map e.candidate=P := by
  ext f; constructor
  · rintro h;obtain ⟨j,hj,rfl⟩ := mem_map.mp h;exact (mem_filter.mp hj).2
  · intro h;obtain ⟨j,_,eq⟩ := mem_map.mp (sub h)
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,eq ▸ h⟩,eq⟩

theorem coords_card (P : Finset (Edge n)) (sub : P⊆e.J) : (e.coords P).card=P.card := by
  rw [←Finset.card_map (f:=e.candidate),e.coords_exact P sub]

theorem missing_original (P : Finset (Edge n)) (sub : P⊆e.J) (y : Fin v→Bool) :
    (P \ (e.unread y).toFinset).card = ((e.coords P).filter (fun j=>y j)).card := by
  have eq : ((e.coords P).filter (fun j=>y j)).map e.candidate=P \ (e.unread y).toFinset := by
    ext f;constructor
    · intro h;obtain ⟨j,hj,rfl⟩ := mem_map.mp h;obtain ⟨hc,keep⟩ := mem_filter.mp hj
      refine mem_sdiff.mpr ⟨(mem_filter.mp hc).2,?_⟩
      intro seen;obtain ⟨i,original,x⟩ := (e.mem_unread y _).mp seen
      have same := e.candidate.injective x
      subst i;simpa [original] using keep
    · intro h;obtain ⟨hp,notseen⟩ := mem_sdiff.mp h;obtain ⟨j,_,rfl⟩ := mem_map.mp (sub hp)
      refine mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,?_⟩,rfl⟩
      cases b:y j
      · exact False.elim (notseen ((e.mem_unread y _).mpr ⟨j,b,rfl⟩))
      · rfl
  rw [←eq,card_map]

end Labels
end MatchingPTAS.Acquisition
