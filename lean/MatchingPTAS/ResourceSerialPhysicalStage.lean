import MatchingPTAS.ResourceSerialPhysicalPosition
import MatchingPTAS.ResourceSerialPaidStage

namespace MatchingPTAS.Resources.Serial

def physicalStage {n v w} (ids:n≤2^v) (es : List (Edge n)) (D K C l : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) : WithGates (Bool×Word (w+D+2)) :=
  let jobs:=fun j=>jobScan (physicalPosition ids es D K C l j pol test rate) (es.length^j) le_rfl (empty w) 0
  let widened:=(List.range (D+1)).map (fun j=>widenAcc (w+D+2) (jobs j).result)
  let added:=addStages widened (empty (w+D+2)) 0
  let out:=signWord added.result
  ⟨out.result,(∑j∈Finset.range (D+1),(jobs j).gates)+added.gates+out.gates⟩

theorem physical_stage {n v w} (ids:n≤2^v) (es : List (Edge n)) (D K C l : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w)
    (safe:es.length<2^w) (range:(es.length+1)^D<2^w) :
    let before:=cacheStage ids es D K C l pol test rate
    let after:=physicalStage ids es D K C l pol test rate
    after.result=before.result ∧ after.gates≤before.gates+(D+1)*((es.length+1)^D*templatePositionCost D v l) := by
  let m:=es.length
  let orig:=fun j=>jobScan (cachedPosition ids es D K C l j pol test rate) (m^j) le_rfl (empty w) 0
  let news:=fun j=>jobScan (physicalPosition ids es D K C l j pol test rate) (m^j) le_rfl (empty w) 0
  let F:=(m+1)^D*templatePositionCost D v l
  have works j (hj:j≤D) : (news j).result=(orig j).result ∧ (news j).gates≤(orig j).gates+F:=by
    have fit : m^j≤(m+1)^D:=(Nat.pow_le_pow_left (Nat.le_succ _) j).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hj)
    have a:=billed_jobs (cachedPosition ids es D K C l j pol test rate) (physicalPosition ids es D K C l j pol test rate)
      (templatePositionCost D v l) (fun x=>physical_position ids es D K C l j pol test rate x hj)
      (m^j) le_rfl (empty w) 0 0 le_rfl
    exact ⟨a.1,a.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ fit) _)⟩
  have rows : (List.range (D+1)).map (fun j=>widenAcc (w+D+2) (news j).result)=
      (List.range (D+1)).map (fun j=>widenAcc (w+D+2) (orig j).result):=by
    apply List.map_congr_left;intro j mem;rw [(works j (Nat.le_of_lt_succ (List.mem_range.mp mem))).1]
  have gates : (∑j∈Finset.range (D+1),(news j).gates)≤(∑j∈Finset.range (D+1),(orig j).gates)+(D+1)*F:=by
    apply (Finset.sum_le_sum (s:=Finset.range (D+1)) (g:=fun j=>(orig j).gates+F)
      (fun j hj=>(works j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2)).trans_eq
    rw [Finset.sum_add_distrib];simp
  simp only [physicalStage,cacheStage]
  change _=_ ∧ (∑j∈Finset.range (D+1),(news j).gates)+_+_≤(∑j∈Finset.range (D+1),(orig j).gates)+_+_+_
  unfold news orig m at rows
  rw [rows]
  exact ⟨rfl,by dsimp only [F,m] at gates;omega⟩

end MatchingPTAS.Resources.Serial
