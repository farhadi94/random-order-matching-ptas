import MatchingPTAS.SamplingOriginalCandidates
import MatchingPTAS.CausalCallCensor

/-! Instantiate the independent label coordinates from the two fixed
physical edge sets, including the empty-set cases. -/
noncomputable section
namespace MatchingPTAS.Acquisition.Labels
open Finset CausalCall EndpointSample
open scoped Classical
variable {n m : ℕ}

def numbering (S : Finset (Edge n)) : Fin S.card ↪ Edge n :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem labels_image (S : Finset (Edge n)) : univ.image (numbering S)=S := by
  ext f
  constructor
  · intro h;obtain ⟨j,_,rfl⟩:=mem_image.mp h;exact (S.equivFin.symm j).property
  · intro hf
    let e : S:=⟨f,hf⟩
    exact mem_image.mpr ⟨S.equivFin e,mem_univ _,by simp [numbering,e]⟩

def fromSets (H J : Finset (Edge n)) (apart : Disjoint H J) (code : Edge n↪Fin m) : Labels n m H.card J.card :=
  ⟨numbering H,numbering J,fun i j eq=>disjoint_left.mp apart (H.equivFin.symm i).property
    (by change numbering H i ∈ J; rw [eq]; exact (J.equivFin.symm j).property),code⟩

theorem reference_labels (H J : Finset (Edge n)) (apart : Disjoint H J) (code : Edge n↪Fin m) :
    univ.image (fromSets H J apart code).marker=H := labels_image _

theorem candidate_labels (H J : Finset (Edge n)) (apart : Disjoint H J) (code : Edge n↪Fin m) :
    (fromSets H J apart code).J=J := by
  change univ.map (numbering J)=J
  rw [Finset.map_eq_image,labels_image]

theorem indexed_dates (H : Finset (Edge n)) (q : Edge n→Bool) :
    hits (numbering H) (fun i=>q (numbering H i))=H.filter (fun e=>q e) := by
  ext f
  constructor
  · intro hf
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hf
    exact mem_filter.mpr ⟨(H.equivFin.symm j).property,(mem_filter.mp hj).2⟩
  · intro hf
    obtain ⟨inside,on⟩:=mem_filter.mp hf
    obtain ⟨i,_,ei⟩:=mem_image.mp ((labels_image H).symm ▸ inside)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by change q (numbering H i)=true; rw [ei]; exact on⟩,ei⟩

theorem indexed_unread (H J : Finset (Edge n)) (apart : Disjoint H J) (code : Edge n↪Fin m)
    (q : Edge n→Bool) :
    let e:=fromSets H J apart code
    (e.unread (fun j=>q (e.candidate j))).toFinset=J.filter (fun f=>q f=false) := by
  intro e
  ext f
  rw [e.mem_unread]
  constructor
  · rintro ⟨j,off,rfl⟩;exact mem_filter.mpr ⟨(J.equivFin.symm j).property,off⟩
  · intro hf
    obtain ⟨inside,off⟩:=mem_filter.mp hf
    obtain ⟨j,_,eq⟩:=mem_image.mp ((labels_image J).symm ▸ inside)
    exact ⟨j,by change q (numbering J j)=false; rw [eq]; exact off,eq⟩

end MatchingPTAS.Acquisition.Labels
