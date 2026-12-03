import MatchingPTAS.SamplingTraceReference
import MatchingPTAS.SamplingReferenceRoom

/-! The old graph used by all price callbacks is determined at the
beginning of the group, even though previously unread old records may
arrive and be archived in any of its windows. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver UnknownLength
open scoped Classical
variable {n k cap b : ℕ}

theorem older_slice (s : ℕ→StageWindows n) (i N : ℕ) (h : i≤N) :
    ∃tail,earlierRecords s N=earlierRecords s i++tail := by
  induction N with
  | zero=>have e : i=0:=by omega
          subst i;exact ⟨[],rfl⟩
  | succ N ih=>
    by_cases e : i=N+1
    · subst i;exact ⟨[],by simp⟩
    · obtain ⟨q,eq⟩:=ih (by omega)
      exact ⟨q++_,by rw [earlierRecords,eq,List.append_assoc]⟩

theorem original_partition (s : ℕ→StageWindows n) (N i : ℕ) (h : i < N) (suffix : List (Record n)) :
    ∃tail,earlierRecords s N++suffix=earlierRecords s i++((s i).first++tail) := by
  obtain ⟨z,eq⟩:=older_slice s (i+1) N (by omega)
  exact ⟨(s i).second++(s i).third++z++suffix,by simp [eq,earlierRecords,List.append_assoc]⟩

theorem frozen_fields (c : CopyCode n k cap b) (j : Fin k) (v : Record n→Vector Bool k)
    (s : ℕ→StageRecords n) (f : Frame n k cap b) (i : ℕ) :
    let st:=trainingFrames c j v s f i
    st.colors=f.colors ∧ st.censors=f.censors := by
  induction i with
  | zero=>exact ⟨rfl,rfl⟩
  | succ i ih=>
    have eq:=frame_progress (s i) c j i (trainingFrames c j v s f i) v
    exact ⟨eq.1.trans ih.1,eq.2.2.trans ih.2⟩

theorem source_after (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k) (xs : List (Record n))
    (space : fits (votesOf v) (bankOf B) xs) (x : Record n) (inside : x∈sourceRows (advance B v xs)) :
    x∈sourceRows B ∨ x∈xs := by
  obtain ⟨l,slot⟩:=(sourceRows_iff _ _).mp inside
  rcases (advanced_mem B v xs space l x).mp slot with old|new
  · exact Or.inl ((sourceRows_iff _ _).mpr ⟨l,old⟩)
  · exact Or.inr new.1

theorem chronological_tags (c : CopyCode n k cap b) (j : Fin k) (vote : Record n→Vector Bool k)
    (s : ℕ→StageWindows n) (r : ℕ→List (Record n)) (f : Frame n k cap b) (i d : ℕ)
    (G : GraphInput n) (allRows tail : List (Record n))
    (decomp : allRows=earlierRecords s i++((s i).first++tail)) (simple : allRows.Nodup)
    (fresh : ∀x∈allRows,x∉sourceRows f.boxes) (fromInput : ∀x∈allRows,x∈G.records)
    (old : ∀x∈sourceRows f.boxes,x∈G.records) :
    let fr:=trainingFrames c j vote (sampleSequence s r) f i
    fits (votesOf vote) (bankOf fr.boxes) (s i).first →
    tagged fr.boxes vote d ((s i).first++tail).toFinset=tagged f.boxes vote d allRows.toFinset ∧
      (∀x∈(s i).first,x∉sourceRows fr.boxes) ∧
      (∀x∈tail,x∉sourceRows fr.boxes ∧ x∉(s i).first) ∧
      (∀x∈sourceRows fr.boxes,x∈G.records) ∧ (∀x∈(s i).first++tail,x∈G.records) := by
  intro fr room
  let pre:=earlierRecords s i
  let first:=(s i).first
  have box : fr.boxes=advance f.boxes vote pre:=boxes_before s r c j i f vote
  have space : fits (votesOf vote) (bankOf f.boxes) pre := by
    apply original_boxes_fit
    intro l
    obtain ⟨rows,h,live,_⟩:=room l
    rw [←box];change isStopped (bankOf fr.boxes l)=false;rw [live];rfl
  have fromPre (x) (hx : x∈pre) : x∈allRows:=decomp ▸ List.mem_append_left _ hx
  have rest (x) (hx : x∈first++tail) : x∈allRows:=decomp ▸ List.mem_append_right _ hx
  have both : (pre++(first++tail)).Nodup:=decomp ▸ simple
  have dis := (List.nodup_append.mp both).2
  have separated (x) (hx : x∈first++tail) : x∉sourceRows fr.boxes := by
    intro known
    rw [box] at known
    rcases source_after f.boxes vote pre space x known with start|inPre
    · exact fresh x (rest x hx) start
    · exact dis.2 x inPre x hx rfl
  refine ⟨?_,fun x hx=>separated x (List.mem_append_left _ hx),?_,?_,fun x hx=>fromInput x (rest x hx)⟩
  · rw [box,decomp]
    exact tagged_after f.boxes vote d pre (first++tail) space (fun x hx=>fresh x (fromPre x hx))
  · intro x hx
    exact ⟨separated x (List.mem_append_right _ hx),fun hy=>(List.nodup_append.mp dis.1).2.2 x hy x hx rfl⟩
  · intro x hx;rw [box] at hx
    exact (source_after f.boxes vote pre space x hx).elim (old x) (fun a=>fromInput x (fromPre x a))

end MatchingPTAS.CausalCall
