import MatchingPTAS.ResourceFamilyLedger
import MatchingPTAS.WeightHorizonDispatch

/-! A bank update retains its old rows until the replacement array is
ready. Independent child transitions run sequentially, so their working
memory contributes only one child peak. Copying the prefix buffer is
charged by its actual number of stored records. -/
noncomputable section
namespace MatchingPTAS.UnknownLength
open Resources.Serial

def ledgerStep {j n w : ℕ} (A : Fin j→OnePass n) (cap count : Word w) (grid : Fin j→Word w)
    (s : BankState A) (x : Record n) (rowBits oldBits : ℕ)
    (run : ∀i,(flag : Bool)→PMF (MeteredChild ((A i).State))) : PMF (MeteredChild (BankState A)) :=
  let cmd:=bankControl count cap grid
  let buf:=if cmd.result.2.1 then s.buf++[x] else s.buf
  let rows:=runChildFamily (fun i=>(A i).State) (fun i=>run i (cmd.result.2.2 i))
  let admin:=cmd.gates+(s.buf.length+buf.length)*rowBits
  let fixed:=w+buf.length*rowBits
  rows.map (fun r=>⟨⟨val cmd.result.1,buf,r.value⟩,fixed+r.stored,admin+r.work,
      oldBits+fixed+(j+5*w+3)+r.peak⟩)

theorem ledger_step_law {j n w : ℕ} (A : Fin j→OnePass n) (cap count : Word w) (grid : Fin j→Word w)
    (s : BankState A) (x : Record n) (rowBits oldBits : ℕ)
    (run : ∀i,(flag : Bool)→PMF (MeteredChild ((A i).State)))
    (child : ∀i f,(run i f).map MeteredChild.value =
      if f then (A i).step (s.branch i) x else PMF.pure (s.branch i)) :
    (ledgerStep A cap count grid s x rowBits oldBits run).map MeteredChild.value =
      controlledStep A cap grid count s x := by
  let cmd:=bankControl count cap grid
  let law:=fun i=>run i (cmd.result.2.2 i)
  let eq:=child_family_law (fun i=>(A i).State) law
  let pack (rows : ∀i,(A i).State) : BankState A :=
    ⟨val cmd.result.1,if cmd.result.2.1 then s.buf++[x] else s.buf,rows⟩
  unfold ledgerStep
  rw [PMF.map_comp]
  change (runChildFamily _ law).map (pack ∘ MeteredChild.value)=
    (drawFamily _ (fun i=>if cmd.result.2.2 i then (A i).step (s.branch i) x else PMF.pure (s.branch i))).map pack
  rw [←PMF.map_comp,eq]
  simp only [law,child]

theorem ledger_step_resources {j n w : ℕ} (A : Fin j→OnePass n)
    (cap count : Word w) (grid : Fin j→Word w) (s : BankState A) (x : Record n)
    (rowBits oldBits limit S W P : ℕ) (length : s.buf.length≤limit)
    (room : val count+1<2^w)
    (run : ∀i,(flag : Bool)→PMF (MeteredChild ((A i).State)))
    (bounded : ∀i f,∀r∈(run i f).support,r.stored≤S ∧ r.work≤W ∧ r.peak≤P) :
    ∀z∈(ledgerStep A cap count grid s x rowBits oldBits run).support,
      z.stored≤w+(limit+1)*rowBits+j*S ∧
      z.work≤5*w+(j+1)*(6*w+1)+(2*limit+1)*rowBits+j*W ∧
      z.peak≤oldBits+(w+(limit+1)*rowBits)+(j+5*w+3)+(j*S+P) := by
  let cmd:=bankControl count cap grid
  let buf:=if cmd.result.2.1 then s.buf++[x] else s.buf
  have cap' : buf.length≤limit+1:=by dsimp [buf];split <;> simp_all <;> omega
  have stored:=Nat.mul_le_mul_right rowBits cap'
  have copy:=Nat.mul_le_mul_right rowBits (show s.buf.length+buf.length≤2*limit+1 by omega)
  let law:=fun i=>run i (cmd.result.2.2 i)
  intro z hz
  obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨rs,rw',rp⟩:=child_family_resources _ law S W P (fun i=>bounded i _) r hr
  have gates:= (bank_control count cap grid room).2.2.2
  change w+buf.length*rowBits+r.stored≤_ ∧
    cmd.gates+(s.buf.length+buf.length)*rowBits+r.work≤_ ∧
    oldBits+(w+buf.length*rowBits)+(j+5*w+3)+r.peak≤_
  change cmd.gates=_ at gates
  omega

end MatchingPTAS.UnknownLength
