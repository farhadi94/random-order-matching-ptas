import MatchingPTAS.SamplingExecutedGroup
import MatchingPTAS.SamplingMarkedKernel

/-! Reference entries in a live numbered price slot come from actual
earlier tagged physical records, including both replay and fresh arrivals. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver
open scoped Classical
variable {n k cap b m : ℕ}

theorem replay_inputs (p : ℚ) (xs kept : List (Record n)) (can : kept∈(replayCoins p xs).support) :
    ∀x∈kept,x∈xs := by
  induction xs using List.reverseRecOn generalizing kept with
  | nil=>simp [replayCoins] at can;subst kept;simp
  | append_singleton xs x ih=>
    unfold replayCoins at can
    rw [List.foldl_append] at can
    obtain ⟨prior,before,after⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
    obtain ⟨coin,_,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp after
    subst kept
    intro y hy
    cases coin with
    | false=>exact List.mem_append_left _ (ih prior before y hy)
    | true=>
      rcases List.mem_cons.mp hy with eq|old
      · exact List.mem_append_right _ (by simp [eq])
      · exact List.mem_append_left _ (ih prior before y old)

theorem observed_old_tags (c : CopyCode n k cap b) (j : Fin k) (i d : ℕ)
    (f : Frame n k cap b) (v : Record n→Vector Bool k) (s : StageRecords n)
    (ref : ∀q x,c.ref (c.group j) q x=beforeHit d q)
    (replayed : (s.replay,chosenBoundary c f s.replay (.reference (c.group j) i))∈
      (tracedEntry c (.reference (c.group j) i) f).support) :
    (s.observed c j f v).toFinset⊆tagged f.boxes v d s.first.toFinset := by
  obtain ⟨rows,included,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp replayed
  have rr : rows=s.replay:=congrArg Prod.fst eq
  intro x hx
  rcases List.mem_append.mp (List.mem_toFinset.mp hx) with fresh|prior
  · obtain ⟨mem,hit⟩:=List.mem_filter.mp (List.mem_reverse.mp fresh)
    have yes:= (Bool.and_eq_true_iff.mp hit).1
    rw [ref] at yes
    exact mem_union_right _ (mem_filter.mpr ⟨List.mem_toFinset.mpr mem,yes⟩)
  · have src:=replay_inputs (c.referenceRate (c.group j) i) _ rows included x (rr ▸ prior)
    obtain ⟨visible,_⟩:=List.mem_filter.mp src
    obtain ⟨held,marked⟩:=List.mem_filter.mp visible
    rw [ref] at marked
    exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨held,marked⟩))

theorem tagged_after (bank : Vector (Box (Record n) cap) k) (vote : Record n→Vector Bool k) (d : ℕ)
    (earlier later : List (Record n)) (fitsOld : fits (votesOf vote) (bankOf bank) earlier)
    (newRows : ∀x∈earlier,x∉sourceRows bank) :
    tagged (advance bank vote earlier) vote d later.toFinset=tagged bank vote d (earlier++later).toFinset :=
  exact_mask_full bank vote earlier later fitsOld newRows (fun z _=>beforeHit d z)
    (fun x yes=>by obtain ⟨l,_,hit⟩:=(before_iff d (vote x)).mp yes;exact ⟨l,hit⟩)

theorem previous_boxes (s : StageRecords n) (c : CopyCode n k cap b) (j : Fin k) (i : ℕ)
    (f : Frame n k cap b) (v : Record n→Vector Bool k) :
    (s.read c j i f v).boxes=advance f.boxes v (s.first++s.second++s.third) := by
  let g:=c.group j
  let ref:=chosenBoundary c f s.replay (.reference g i)
  let h:=frameRows c (.reference g i) v s.first ref
  let cand:=chosenBoundary c h [] (.candidates g i)
  let q:=frameRows c (.candidates g i) v s.second cand
  let deg:=chosenBoundary c q [] (.degrees g i)
  have H:=read_arrays .reference c j i v s.first ref
  have Q:=read_arrays .candidates c j i v s.second cand
  have Z:=read_arrays .degrees c j i v s.third deg
  have e₁ : h.boxes=advance f.boxes v s.first:=H.2.2.2.1
  have e₂ : q.boxes=advance h.boxes v s.second:=Q.2.2.2.1
  apply Z.2.2.2.1.trans
  change advance q.boxes v s.third=_
  rw [e₂,e₁];simp [advance,List.foldl_append]

def earlierRecords (s : ℕ→StageWindows n) : ℕ→List (Record n)
  | 0=>[]
  | i+1=>earlierRecords s i++((s i).first++(s i).second++(s i).third)

theorem boxes_before (s : ℕ→StageWindows n) (r : ℕ→List (Record n)) (c : CopyCode n k cap b)
    (j : Fin k) (i : ℕ) (f : Frame n k cap b) (v : Record n→Vector Bool k) :
    (trainingFrames c j v (sampleSequence s r) f i).boxes=advance f.boxes v (earlierRecords s i) := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [trainingFrames,previous_boxes,ih];simp [earlierRecords,advance,List.foldl_append,sampleSequence,StageWindows.fill]

end MatchingPTAS.CausalCall
