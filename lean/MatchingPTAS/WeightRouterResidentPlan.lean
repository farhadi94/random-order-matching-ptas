import MatchingPTAS.WeightRouterResidentScan

namespace MatchingPTAS.WeightBlocks
open Resources Finset UnknownLength
variable {n:ℕ}

private theorem cast_view {α β:Type} (h:α=β) (x:β):HEq (h.mpr x) x:=by cases h;rfl


private structure Located {A:Labeled n} (D:ChildArrayDecoder A) (limit:ℕ) (Choices:Type) (header:Choices→ℕ) where
  plan:ResidentPlan D
  size:plan.limit≤limit
  scanned:∀sc:Choices,{s:ResidentScan plan//s.headers≤header sc}

private def moveLocated {A A':Labeled n} (h:A=A') {D:ChildArrayDecoder A} {D':ChildArrayDecoder A'}
    (dec:HEq D D') {limit:ℕ} {Choices:Type} {head:Choices→ℕ} (z:Located D limit Choices head) :
    Located D' limit Choices head:=by cases h;cases dec;exact z

private noncomputable def boundedHorizon (N cap L W:ℕ) (big:ℕ→Labeled n) (D:∀j,ChildArrayDecoder (big j))
    (r:∀j,ResidentPlan (D j)) :
    Located (horizonRows cap L W big N D) (max (2*n*cap) (r (min N (n*n))).limit)
      (∀j,ResidentScan (r j)) (fun s=>max 2 (s (min N (n*n))).headers):=by
  by_cases small:N≤2*n*cap
  · have dec:N.decLe (2*n*cap)=isTrue small:=Subsingleton.elim _ _
    simp only [horizonRows,byHorizon,dec,id_eq]
    refine moveLocated (A:=bufferedBranch n (2*n*cap) L W) (A':=byHorizon n cap L W big N)
      (by simp [byHorizon,small]) ?_ ⟨bankResidents (d:=1) _ (fun _=>0) (fun _=>0) _ _ W _ (fun _=>noResidents W),?_,?_⟩
    · simp only [horizonRows,byHorizon,dec,id_eq];exact (cast_view _ _).symm
    · change 2*n*cap+(∑_:Fin 1,0)≤_;simp
    · intro sc
      refine ⟨bankScan (d:=1) _ _ _ _ _ _ _ _ (fun _=>emptyScan W),?_⟩
      change 1+(∑_:Fin 1,1)≤max 2 _;simp
  · have dec:N.decLe (2*n*cap)=isFalse small:=Subsingleton.elim _ _
    simp only [horizonRows,byHorizon,dec,id_eq]
    refine moveLocated (A:=big (min N (n*n))) (A':=byHorizon n cap L W big N)
      (by simp [byHorizon,small]) ?_ ⟨r _,le_max_right ..,fun sc=>⟨sc _,le_max_right ..⟩⟩
    simp only [horizonRows,byHorizon,dec,id_eq];exact (cast_view _ _).symm

noncomputable def horizonResidents (N cap L W:ℕ) (big:ℕ→Labeled n) (D:∀j,ChildArrayDecoder (big j))
    (r:∀j,ResidentPlan (D j)) : ResidentPlan (horizonRows cap L W big N D):=(boundedHorizon N cap L W big D r).plan

theorem horizon_resident_size (N cap L W:ℕ) (big:ℕ→Labeled n) (D:∀j,ChildArrayDecoder (big j))
    (r:∀j,ResidentPlan (D j)) :
    (horizonResidents N cap L W big D r).limit≤max (2*n*cap) (r (min N (n*n))).limit :=
  (boundedHorizon N cap L W big D r).size

noncomputable def horizonScan (N cap L W:ℕ) (big:ℕ→Labeled n) (D:∀j,ChildArrayDecoder (big j))
    (r:∀j,ResidentPlan (D j)) (sc:∀j,ResidentScan (r j)) :
    {s:ResidentScan (horizonResidents N cap L W big D r)//s.headers≤max 2 (sc (min N (n*n))).headers}:=
  (boundedHorizon N cap L W big D r).scanned sc

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open WeightBlocks UnknownLength Resources Finset

noncomputable def fairResidentPlan {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold s e retries:ℕ) :
    ResidentPlan (fairEOFDecoder t hb I n h Q threshold s e retries):=by
  apply bankResidents
  intro i
  apply horizonResidents
  intro j
  exact fairResidents ..

theorem fair_resident_size {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold s e retries:ℕ) :
    let r:=fairResidentPlan t hb I n h Q threshold s e retries
    let a:=t.program I n scoreDen
    let factor:ℝ:=1+1/(b:ℝ)/((b^b:ℕ):ℝ)
    r.limit≤2*n*(b^b*b*level b n h)+bankSize n factor*max (2*n*threshold) (2*a.K*t.capacity I n) := by
  intro r a factor
  apply Nat.add_le_add_left
  apply (Finset.sum_le_sum (g:=fun _:Fin (bankSize n factor)=>max (2*n*threshold) (2*a.K*t.capacity I n)) (fun j _=>horizon_resident_size _ _ _ _ _ _ _)).trans_eq
  simp [nsmul_eq_mul]


noncomputable def fairResidentScan {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold s e retries:ℕ) : ResidentScan (fairResidentPlan t hb I n h Q threshold s e retries):=by
  apply bankScan
  intro i
  exact (horizonScan _ _ _ _ _ _ _ (fun j=>fairScan ..)).val

theorem fair_scan_headers {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold s e retries:ℕ) :
    let p:=fairResidentScan t hb I n h Q threshold s e retries
    let a:=t.program I n scoreDen
    let factor:ℝ:=1+1/(b:ℝ)/((b^b:ℕ):ℝ)
    p.headers≤1+bankSize n factor*max 2 (2*a.K+1) := by
  intro p a ratio
  apply Nat.add_le_add_left
  apply (Finset.sum_le_sum (g:=fun _:Fin (bankSize n ratio)=>max 2 (2*a.K+1)) (fun i _=>(horizonScan _ _ _ _ _ _ _ _).property)).trans_eq
  simp [nsmul_eq_mul]

end MatchingPTAS.CausalCall
