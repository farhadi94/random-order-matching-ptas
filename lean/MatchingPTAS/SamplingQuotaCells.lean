import MatchingPTAS.SamplingExecutedGroup

/-! A list of realized window slices has exactly the event sequence
produced by the actual quotas, including all zero-length boundaries. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources SamplingDriver
variable {n k : ℕ}

abbrev SlicedWindow (n k : ℕ):=Window k×List (Record n)

def realizedQuota (s : SlicedWindow n k):= (s.1,s.2.length)

theorem quota_cells (s : List (SlicedWindow n k)) (tail : List (Window k×ℕ)) (endRows : List (Record n)) :
    blockTrace (s.map realizedQuota++tail) (s.flatMap Prod.snd++endRows)=
      (s.flatMap (fun p=>cellOps p.1 p.2))++blockTrace tail endRows := by
  induction s with
  | nil=>rfl
  | cons head s ih=>
    obtain ⟨w,xs⟩:=head
    simp only [List.map_cons,List.flatMap_cons,realizedQuota,List.cons_append,List.append_assoc,
      blockTrace,List.take_left,List.drop_left,ih,cellOps]

theorem split_quota_cells (plan : List (Window k×ℕ)) (xs : List (Record n))
    (enough : (plan.map Prod.snd).sum≤xs.length) :
    ∃s : List (SlicedWindow n k),∃tail,s.map realizedQuota=plan ∧ xs=s.flatMap Prod.snd++tail := by
  induction plan generalizing xs with
  | nil=>exact ⟨[],xs,rfl,rfl⟩
  | cons h plan ih=>
    obtain ⟨w,q⟩:=h
    simp only [List.map_cons,List.sum_cons] at enough
    obtain ⟨s,tail,sizes,rest⟩:=ih (xs.drop q) (by rw [List.length_drop];omega)
    refine ⟨(w,xs.take q)::s,tail,?_,?_⟩
    · simp [realizedQuota,sizes,List.length_take,min_eq_left (by omega : q≤xs.length)]
    · simpa only [List.flatMap_cons,List.append_assoc,←rest] using (List.take_append_drop q xs).symm

def slicesAt (g : Fin k) (s : StageWindows n) (i : ℕ) : List (SlicedWindow n k) :=
  [(.reference g i,s.first),(.candidates g i,s.second),(.degrees g i,s.third),(.close g i,[])]
def slices (g : Fin k) (s : ℕ→StageWindows n) : ℕ→List (SlicedWindow n k)
  | 0=>[]
  | i+1=>slices g s i++slicesAt g (s i) i

theorem training_slices (g : Fin k) (s : ℕ→StageWindows n) (N : ℕ) :
    (slices g s N).flatMap (fun a=>cellOps a.1 a.2)=trainingOps g s N := by
  induction N with
  | zero=>rfl
  | succ i ih=>simp [slices,trainingOps,List.flatMap_append,ih,slicesAt,StageWindows.ops]

theorem block_training (g : Fin k) (s : ℕ→StageWindows n) (N : ℕ) (later : List (Window k×ℕ))
    (ys : List (Record n)) :
    let windows:=slices g s N++[(Window.freeze g N,[])]
    blockTrace (windows.map realizedQuota++later) (windows.flatMap Prod.snd++ys)=
      (trainingOps g s N++cellOps (.freeze g N) [])++blockTrace later ys := by
  intro windows
  rw [quota_cells]
  simp [windows,training_slices,List.flatMap_append]

end MatchingPTAS.CausalCall
