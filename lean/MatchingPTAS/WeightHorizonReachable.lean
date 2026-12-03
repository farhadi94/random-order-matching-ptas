import MatchingPTAS.WeightHorizonLedger
import MatchingPTAS.UnknownLengthMachine

/-! On a real bank prefix, an unfinished child has seen the entire prefix.
A completed child retains its state without running another transition.
Thus per-child work bounds are needed only on inputs the child receives. -/
noncomputable section
namespace MatchingPTAS.UnknownLength
open Resources.Serial

theorem reached_branch {n j : ℕ} (A : Fin j → OnePass n) (N : Fin j → ℕ) (cap : ℕ)
    (xs : List (Record n)) (s : BankState A) (live : s∈(bankRead A N cap xs).support) (i : Fin j) :
    s.branch i∈((A i).read (A i).start (xs.take (N i))).support := by
  let project:=fun (_ : ℕ) (_ : List (Record n)) (y : (A i).State)=>PMF.pure y
  have law:=bank_coordinate A N cap xs i project
  simp only [project,PMF.bind_pure] at law
  rw [←law]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨s,live,by simp⟩

def dispatchBranch {n j : ℕ} (A : Fin j → OnePass n) (s : BankState A) (x : Record n)
    (held : ∀i,(A i).State → ℕ)
    (advance : ∀i,(A i).State → Record n → PMF (MeteredChild (A i).State))
    (i : Fin j) (flag : Bool) : PMF (MeteredChild (A i).State) :=
  if flag then advance i (s.branch i) x else PMF.pure ⟨s.branch i,held i (s.branch i),0,0⟩

theorem active_bank_update {n j w : ℕ} (A : Fin j → OnePass n) (N : Fin j → ℕ) (cap : ℕ)
    (xs : List (Record n)) (s : BankState A) (live : s∈(bankRead A N cap xs).support)
    (x : Record n) (lim clock : Word w) (grid : Fin j → Word w)
    (clockEq : val clock=xs.length) (limEq : val lim=cap) (gridEq : ∀i,val (grid i)=N i)
    (room : val clock+1<2^w) (rowBits oldBits S W P : ℕ)
    (held : ∀i,(A i).State → ℕ) (advance : ∀i,(A i).State → Record n → PMF (MeteredChild (A i).State))
    (resident : ∀i z,z∈((A i).read (A i).start (xs.take (N i))).support → held i z≤S)
    (active : ∀i,xs.length<N i → ∀z∈((A i).read (A i).start xs).support,
      (advance i z x).map MeteredChild.value=(A i).step z x ∧
      ∀r∈(advance i z x).support,r.stored≤S ∧ r.work≤W ∧ r.peak≤P) :
    let run:=dispatchBranch A s x held advance
    let measured:=ledgerStep A lim clock grid s x rowBits oldBits run
    measured.map MeteredChild.value=bankStep A N cap s x ∧
    ∀z∈measured.support,z.stored≤w+(cap+1)*rowBits+j*S ∧
      z.work≤5*w+(j+1)*(6*w+1)+(2*cap+1)*rowBits+j*W ∧
      z.peak≤oldBits+(w+(cap+1)*rowBits)+(j+5*w+3)+(j*S+P) := by
  intro run measured
  obtain ⟨time,buffer⟩:=bank_shape A N cap xs s live
  let flag:=fun i=>(bankControl clock lim grid).result.2.2 i
  have licensed (i : Fin j) : flag i=decide (xs.length<N i):=by
    rw [show flag i=decide (val clock<val (grid i)) from (bank_control clock lim grid room).2.2.1 i,clockEq,gridEq]
  have retained (i : Fin j) := reached_branch A N cap xs s live i
  have sent (i : Fin j) (h:xs.length<N i) := active i h (s.branch i)
    (by simpa only [List.take_of_length_le h.le] using retained i)
  let use:=fun (i : Fin j) (_ : Bool)=>run i (flag i)
  have law (i : Fin j) : (run i (flag i)).map MeteredChild.value=
      (if flag i then (A i).step (s.branch i) x else PMF.pure (s.branch i)) := by
    by_cases on:xs.length<N i
    · simpa [run,dispatchBranch,licensed,on] using (sent i on).1
    · simp [run,dispatchBranch,licensed,on,PMF.pure_map]
  have bounds (i : Fin j) (_ : Bool) : ∀r∈(use i false).support,r.stored≤S ∧ r.work≤W ∧ r.peak≤P := by
    by_cases on:xs.length<N i
    · simpa [use,run,dispatchBranch,licensed,on] using (sent i on).2
    · intro r hr
      simp only [use,run,dispatchBranch,licensed,decide_eq_true_eq,if_neg on,PMF.support_pure,Set.mem_singleton_iff] at hr
      subst r
      exact ⟨resident i _ (retained i),Nat.zero_le _,Nat.zero_le _⟩
  constructor
  · dsimp only [measured]
    unfold ledgerStep
    rw [PMF.map_comp]
    let pack:=fun rows : ∀i,(A i).State=>
      (⟨val (bankControl clock lim grid).result.1,
        if (bankControl clock lim grid).result.2.1 then s.buf++[x] else s.buf,rows⟩ : BankState A)
    change (runChildFamily _ (fun i=>run i (flag i))).map (pack ∘ MeteredChild.value)=_
    rw [←PMF.map_comp,child_family_law]
    simp_rw [law]
    exact controlled_step A N cap lim grid clock s x room (clockEq.trans time.symm) limEq gridEq
  · exact ledger_step_resources A lim clock grid s x rowBits oldBits cap S W P
      (by rw [buffer,List.length_take];exact Nat.min_le_left ..) room use (fun i f=>bounds i f)

end MatchingPTAS.UnknownLength
