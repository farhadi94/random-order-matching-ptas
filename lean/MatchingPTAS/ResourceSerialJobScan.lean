import MatchingPTAS.ResourceSerialPhysical

namespace MatchingPTAS.Resources.Serial

def jobScan {w N : ℕ} (jobs : Fin N→WithGates (Bool × Word w)) (i : ℕ) (hi : i≤N)
    (s : Acc w) (spent : ℕ) : WithGates (Acc w) :=
  match i with
  | 0=>⟨s,spent⟩
  | i+1=>let term:=jobs ⟨i,hi⟩;let next:=deposit s term.result
         jobScan jobs i (by omega) next.result (spent+term.gates+next.gates)

theorem term_magnitude {w} (e : Bool×Word w) : (termValue e).natAbs=val e.2:=by
  rcases e with ⟨b,e⟩;cases b <;> simp [termValue]

theorem job_scan {w N : ℕ} (jobs : Fin N→WithGates (Bool×Word w)) (i : ℕ) (hi : i≤N)
    (s : Acc w) (spent G : ℕ) (cost : ∀j,(jobs j).gates≤G) :
    (jobScan jobs i hi s spent).result=(runTerms (fun j=>(jobs j).result) i hi s).result ∧
    (jobScan jobs i hi s spent).gates≤spent+i*(G+5*w) := by
  induction i generalizing spent s with
  | zero=>simp [jobScan,runTerms]
  | succ i ih=>
    let j : Fin N:=⟨i,hi⟩
    let term:=jobs j
    let next:=deposit s term.result
    obtain ⟨out,work⟩:=ih (by omega) next.result (spent+term.gates+next.gates)
    have d : next.gates=5*w:=by
      unfold next deposit;split <;> apply plus_gates
    have c : term.gates≤G:=cost j
    refine ⟨out,work.trans ?_⟩
    rw [show (i+1)*(G+5*w)=i*(G+5*w)+(G+5*w) by ring];omega

theorem job_sum {w N} (jobs : Fin N→WithGates (Bool×Word w)) (f : Fin N→ℤ) (H G : ℕ)
    (agree : ∀i,termValue (jobs i).result=f i) (cost : ∀i,(jobs i).gates≤G)
    (size : ∀i,(f i).natAbs≤H) (space : N*H<2^w) :
    let r:=jobScan jobs N le_rfl (empty w) 0
    signed r.result=Resources.scan f N le_rfl 0 ∧ r.gates≤N*(G+5*w) := by
  let terms:=fun j=>(jobs j).result
  have bound (j : Fin N) : val (terms j).2≤H:=by rw [←term_magnitude,agree];exact size j
  obtain ⟨out,_,costs⟩:=runTerms_spec terms H bound N le_rfl (empty w) (by simpa [used,empty] using space)
  obtain ⟨same,work⟩:=job_scan jobs N le_rfl (empty w) 0 G cost
  constructor
  · rw [same,out,show (termValue ∘ terms)=f from funext agree];simp [signed,empty]
  · simpa only [Nat.zero_add] using work

end MatchingPTAS.Resources.Serial
