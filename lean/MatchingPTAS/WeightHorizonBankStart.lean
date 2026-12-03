import MatchingPTAS.WeightHorizonInit
import MatchingPTAS.WeightHorizonLedger

/-! Initialization of a length bank. The size circuit and each horizon
register are evaluated once before initializing the child copies. Their
resident words stay in memory while each subsequent child is created. -/
noncomputable section
namespace MatchingPTAS.UnknownLength
open Resources.Serial

def ledgerStart {n j w t : ℕ} (A : Fin j → OnePass n) (countWidth : ℕ)
    (size : WithGates (Word t)) (grid : Fin j → WithGates (Word w))
    (setupScratch : ℕ) (start : ∀i,PMF (MeteredChild (A i).State)) : PMF (MeteredChild (BankState A)) :=
  let fixed:=t+countWidth+j*w
  let work:=size.gates+(∑i,(grid i).gates)+fixed
  (runChildFamily (fun i=>(A i).State) start).map (fun r=>
    ⟨⟨0,[],r.value⟩,fixed+r.stored,work+r.work,max (fixed+setupScratch) (fixed+r.peak)⟩)

theorem ledger_start_law {n j w t : ℕ} (A : Fin j → OnePass n) (countWidth : ℕ)
    (size : WithGates (Word t)) (grid : Fin j → WithGates (Word w)) (setupScratch : ℕ)
    (start : ∀i,PMF (MeteredChild (A i).State)) (law : ∀i,(start i).map MeteredChild.value=(A i).start) :
    (ledgerStart A countWidth size grid setupScratch start).map MeteredChild.value=bankStart A := by
  let pack:=fun s : ∀i,(A i).State=>(⟨0,[],s⟩ : BankState A)
  unfold ledgerStart
  rw [PMF.map_comp]
  change (runChildFamily _ start).map (pack ∘ MeteredChild.value)=_
  rw [←PMF.map_comp,child_family_law]
  simp only [law,bankStart,pack]

theorem ledger_start_resources {n j w t : ℕ} (A : Fin j → OnePass n) (countWidth : ℕ)
    (size : WithGates (Word t)) (grid : Fin j → WithGates (Word w)) (setupScratch S W P : ℕ)
    (start : ∀i,PMF (MeteredChild (A i).State))
    (limits : ∀i,∀r∈(start i).support,r.stored≤S ∧ r.work≤W ∧ r.peak≤P) :
    let fixed:=t+countWidth+j*w
    ∀a∈(ledgerStart A countWidth size grid setupScratch start).support,
      a.stored≤fixed+j*S ∧ a.work≤size.gates+(∑i,(grid i).gates)+fixed+j*W ∧
        a.peak≤fixed+max setupScratch (j*S+P) := by
  intro fixed a ha
  obtain ⟨r,hr,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp ha
  obtain ⟨s,c,p⟩:=child_family_resources _ start S W P limits r hr
  refine ⟨Nat.add_le_add_left s _,Nat.add_le_add_left c _,?_⟩
  change max (fixed+setupScratch) (fixed+r.peak)≤_
  omega

end MatchingPTAS.UnknownLength
