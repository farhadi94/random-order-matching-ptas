import MatchingPTAS.ResourceGeometricCopy
import MatchingPTAS.ResourceTraceBudget
import MatchingPTAS.ResourceDecoderCost

/-! # Counters for the actual physical stage and EOF loops -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

/-- This charges one table scan at a given root. stageCalls itself charges
n roots on a common array; using it for one root gives a convenient uniform
upper bound even when different roots see different arrays. -/
def rootWork (kernel : ScoreKernel) (rows : List (Record n)) (v : Fin n) : ℕ :=
  let es:=(rows.map Record.edge).dedup
  let localRows:=readView es v kernel.radius
  stageCalls localRows.get kernel.inner kernel.support

def workOnBoundary (code : CopyCode n k cap b) (kernel : Fin k→ScoreKernel)
    (s : Frame n k cap b) : Window k→ℕ
  | .candidates g _=>∑ j : Fin k,if code.group j=g then
      match s.scratch[j.val] with
      | .reference _ (.live rows _) => ∑ v : Fin n, rootWork (kernel j) rows v
      | _=>0
    else 0
  | _=>0

def rootBound (n cap D : ℕ) := n*((D+1)*(cap+1)^D*(2^D*(2^D*2^D)))

theorem rootWork_le (ker : ScoreKernel) (rows : List (Record n)) (v : Fin n) (fit : rows.length≤cap)
    (D : ℕ) (hk : ker.support≤D) : rootWork ker rows v≤rootBound n cap D := by
  let es:=(rows.map Record.edge).dedup
  let xs:=readView es v ker.radius
  have a : es.length≤rows.length := by simpa [es] using (List.dedup_sublist (rows.map Record.edge)).length_le
  have xlen : xs.length≤cap := (List.length_filter_le _ _).trans (a.trans fit)
  let job : KernelJob n cap := ⟨xs,xlen,ker.inner,ker.support⟩
  have h:=calls_over_run (k:=1) [job] 1 D (by simp) (by intro j hj;simpa [job] using (List.mem_singleton.mp hj ▸ hk))
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,one_mul,rootBound,rootWork,job,KernelJob.cost,xs,es] using h

theorem workOnBoundary_le (code : CopyCode n k cap b) (kernel : Fin k→ScoreKernel) (s : Frame n k cap b)
    (D : ℕ) (lim : ∀j,(kernel j).support≤D) (w : Window k) :
    workOnBoundary code kernel s w≤k*(n*rootBound n cap D) := by
  cases w with
  | mark|reference|degrees|close|freeze=>exact Nat.zero_le _
  | candidates g i=>
    have each (j : Fin k) :
        (if code.group j=g then match s.scratch[j.val] with
          | .reference _ (.live rows _) => ∑v : Fin n,rootWork (kernel j) rows v
          | _=>0 else 0)≤n*rootBound n cap D := by
      split
      · cases slot : s.scratch[j.val] with
        | reference state box=>
          cases box with
          | live rows fit=>simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun v _=>rootWork_le (kernel j) rows v fit D (lim j)))
          | stopped=>exact Nat.zero_le _
        | candidates|degrees|frozen|stopped=>exact Nat.zero_le _
      · exact Nat.zero_le _
    simpa [workOnBoundary] using (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j))

def opWork (code : CopyCode n k cap b) (kernel : Fin k→ScoreKernel) (s : Frame n k cap b) :
    Op (Window k) (Record n)→ℕ
  | .boundary w=>workOnBoundary code kernel s w
  | .arrival ..=>0

/-- Use any sequence of snapshots, in particular the actual state presented
to each chronological instruction. Aborted snapshots may be given any
live placeholder when bounding the unused calls. -/
theorem physical_table_work (code : CopyCode n k cap b) (kernel : Fin k→ScoreKernel) (D : ℕ)
    (lim : ∀j,(kernel j).support≤D) (ss : List (Window k×ℕ)) (xs : List (Record n))
    (s : ℕ→Frame n k cap b) :
    let ops:=blockTrace ss xs
    (ops.zipIdx.map (fun pair=>opWork code kernel (s pair.2) pair.1)).sum≤ss.length*(k*(n*rootBound n cap D)) := by
  let B:=k*(n*rootBound n cap D)
  have aux (ops : List (Op (Window k) (Record n))) (d : ℕ) :
      ((ops.zipIdx d).map (fun pair=>opWork code kernel (s pair.2) pair.1)).sum≤(ops.map (Op.cost 0 B)).sum := by
    induction ops generalizing d with
    | nil=>simp
    | cons t ts ih=>
      have one : opWork code kernel (s d) t≤t.cost 0 B := by
        cases t with
        | boundary w=>exact workOnBoundary_le code kernel _ D lim w
        | arrival=>rfl
      simp only [List.zipIdx_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add one (ih _)
  intro ops
  have h:=aux ops 0
  simpa only [ops,trace_cost,Nat.mul_zero,Nat.zero_add] using h

end MatchingPTAS.Resources
