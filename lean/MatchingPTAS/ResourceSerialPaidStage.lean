import MatchingPTAS.ResourceSerialPaidTerm
import MatchingPTAS.ResourceSerialStageWord

namespace MatchingPTAS.Resources.Serial

/-- A pointwise refinement of the tuple evaluator can be substituted in the
register scan without changing the running sum or replaying an old job. -/
theorem billed_jobs {w N} (old new : Fin N→WithGates (Bool×Word w)) (h : ℕ)
    (same : ∀i,(new i).result=(old i).result ∧ (new i).gates≤(old i).gates+h)
    (i : ℕ) (idx:i≤N) (s : Acc w) (q q' : ℕ) (lag:q'≤q) :
    let b:=jobScan new i idx s q'
    let a:=jobScan old i idx s q
    b.result=a.result ∧ b.gates≤a.gates+i*h := by
  have aux (i : ℕ) (room:i≤N) (s : Acc w) (p p' e : ℕ) (start:p'≤p+e) :
      (jobScan new i room s p').result=(jobScan old i room s p).result ∧
      (jobScan new i room s p').gates≤(jobScan old i room s p).gates+i*h+e:=by
    induction i generalizing s p p' e with
    | zero=>simpa [jobScan] using start
    | succ i ih=>
      let j : Fin N:=⟨i,room⟩
      obtain ⟨v,c⟩:=same j
      simp only [jobScan,show (new ⟨i,room⟩).result=_ from v]
      have ext:=ih (by omega) (deposit s (old j).result).result
        (p+(old j).gates+(deposit s (old j).result).gates)
        (p'+(new j).gates+(deposit s (old j).result).gates) (e+h) (by omega)
      refine ⟨ext.1,?_⟩
      simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ext.2
  simpa only [Nat.add_zero] using aux i idx s q q' 0 (by simpa using lag)

def cacheStage {n v w} (ids:n≤2^v) (es : List (Edge n)) (D K C l : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) : WithGates (Bool×Word (w+D+2)) :=
  let jobs:=fun j=>jobScan (cachedPosition ids es D K C l j pol test rate) (es.length^j) le_rfl (empty w) 0
  let widened:=(List.range (D+1)).map (fun j=>widenAcc (w+D+2) (jobs j).result)
  let added:=addStages widened (empty (w+D+2)) 0
  let out:=signWord added.result
  ⟨out.result,(∑j∈Finset.range (D+1),(jobs j).gates)+added.gates+out.gates⟩

theorem cache_stage {n v w} (ids:n≤2^v) (es : List (Edge n)) (D K C l : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w)
    (safe:es.length<2^w) (range:(es.length+1)^D<2^w) :
    let before:=stageWord es D K C l pol test rate
    let after:=cacheStage ids es D K C l pol test rate
    after.result=before.result ∧ after.gates≤before.gates+(D+1)*((es.length+1)^D*lookupBudget D v) := by
  let m:=es.length
  let orig:=fun j=>jobScan (position es D K C l j pol test rate) (m^j) le_rfl (empty w) 0
  let news:=fun j=>jobScan (cachedPosition ids es D K C l j pol test rate) (m^j) le_rfl (empty w) 0
  let F:=(m+1)^D*lookupBudget D v
  have works j (hj:j≤D) : (news j).result=(orig j).result ∧ (news j).gates≤(orig j).gates+F:=by
    have fit : m^j≤(m+1)^D:=(Nat.pow_le_pow_left (Nat.le_succ _) j).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hj)
    have a:=billed_jobs (position es D K C l j pol test rate) (cachedPosition ids es D K C l j pol test rate)
      (lookupBudget D v) (fun x=>cached_position ids es D K C l j pol test rate x hj safe (x.isLt.trans (fit.trans_lt range)))
      (m^j) le_rfl (empty w) 0 0 le_rfl
    exact ⟨a.1,a.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ fit) _)⟩
  have rows : (List.range (D+1)).map (fun j=>widenAcc (w+D+2) (news j).result)=
      (List.range (D+1)).map (fun j=>widenAcc (w+D+2) (orig j).result):=by
    apply List.map_congr_left;intro j mem;rw [(works j (Nat.le_of_lt_succ (List.mem_range.mp mem))).1]
  have gates : (∑j∈Finset.range (D+1),(news j).gates)≤(∑j∈Finset.range (D+1),(orig j).gates)+(D+1)*F:=by
    apply (Finset.sum_le_sum (s:=Finset.range (D+1)) (g:=fun j=>(orig j).gates+F)
      (fun j hj=>(works j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2)).trans_eq
    rw [Finset.sum_add_distrib];simp
  simp only [cacheStage,stageWord]
  change _=_ ∧ (∑j∈Finset.range (D+1),(news j).gates)+_+_≤(∑j∈Finset.range (D+1),(orig j).gates)+_+_+_
  unfold news orig m at rows
  rw [rows]
  exact ⟨rfl,by dsimp only [F,m] at gates;omega⟩

end MatchingPTAS.Resources.Serial
