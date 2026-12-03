import MatchingPTAS.WeightRoutedChildStep
import MatchingPTAS.WeightHorizonReachable
import MatchingPTAS.WeightHorizonBankStart
import MatchingPTAS.WeightOperationalBuffer

/-! Combine the known-length readers into one bounded-integer reader.
The fixed horizon table and the old bank are included throughout an
arrival while child states are replaced in sequence. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources Resources.Serial

structure ChildReader {n : ℕ} (A : Labeled n) where
  resident : A.core.State → ℕ
  start : PMF (MeteredChild A.core.State)
  step : A.core.State → Record n → PMF (MeteredChild A.core.State)

def bankHeader (j w t : ℕ) := t+j*w

def bankResident {n j : ℕ} (A : Fin j → Labeled n) (N : Fin j → ℕ) (pick : ℕ → Fin j)
    (cap L W w R t : ℕ) (r : ∀i,ChildReader (A i)) (s : (polyBank A N pick cap L W).core.State) :=
  bankHeader j w t+w+s.buf.length*R+∑i,(r i).resident (s.branch i)

def bankStoredLimit (j w t cap R S : ℕ) := bankHeader j w t+w+(cap+1)*R+j*S

def bankWorkLimit (j w cap R W setup : ℕ) :=
  max (setup+j*W) (5*w+(j+1)*(6*w+1)+(2*cap+1)*R+j*W)

def bankPeakLimit (j w t cap R S P setupScratch : ℕ) :=
  let header:=bankHeader j w t
  let old:=bankStoredLimit j w t cap R S
  max (header+w+max setupScratch (j*S+P))
    (header+old+(w+(cap+1)*R)+(j+5*w+3)+(j*S+P))

def withHeader (h : ℕ) (q : MeteredChild α) : MeteredChild α := ⟨q.value,h+q.stored,q.work,h+q.peak⟩

def bankReader {n j w t : ℕ} (A : Fin j → Labeled n) (N : Fin j → ℕ) (pick : ℕ → Fin j)
    (cap L W R setupScratch : ℕ) (sz : WithGates (Word t)) (grid : Fin j → WithGates (Word w))
    (r : ∀i,ChildReader (A i)) : ChildReader (polyBank A N pick cap L W) where
  resident:=bankResident A N pick cap L W w R t r
  start:=ledgerStart (fun i=>(A i).core) w sz grid setupScratch (fun i=>(r i).start)
  step:=fun s e=>
    let inner:=fun i=>(A i).core
    let child:=dispatchBranch inner s e (fun i=>(r i).resident) (fun i=>(r i).step)
    let keep:=bankResident A N pick cap L W w R t r s
    (ledgerStep inner (fromNat w cap) (fromNat w s.count) (fun i=>(grid i).result) s e R keep child).map
      (withHeader (bankHeader j w t))

theorem bank_reader_cost {n j b w t : ℕ} (A : Fin j → Labeled n) (N : Fin j → ℕ) (pick : ℕ → Fin j)
    (cap L W R setupScratch S work P : ℕ) (sz : WithGates (Word t)) (grid : Fin j → WithGates (Word w))
    (countRoom : n*n<2^w) (capRoom : cap<2^w) (exactGrid : ∀i,val (grid i).result=N i)
    (r : ∀i,ChildReader (A i))
    (child : ∀i,RoutedChild (b:=b) (A i) (r i).resident (r i).start (r i).step S work P) :
    let A':=polyBank A N pick cap L W
    let reader:=bankReader A N pick cap L W R setupScratch sz grid r
    let setup:=sz.gates+(∑i,(grid i).gates)+(t+w+j*w)
    RoutedChild (b:=b) A' reader.resident reader.start reader.step (bankStoredLimit j w t cap R S)
      (bankWorkLimit j w cap R work setup) (bankPeakLimit j w t cap R S P setupScratch) := by
  intro A' reader setup
  let inner:=fun i=>(A i).core
  let h:=bankHeader j w t
  have reached (g : GraphInput n) (integers : IntegerInput g (b^b)) (xs : List (Record n))
      (size : xs.length≤n*n) (valid : ∀x∈xs,GoodLabel g (b^b) x) (s : A'.core.State)
      (live : s∈(A'.core.read A'.core.start xs).support) :
      reader.resident s≤bankStoredLimit j w t cap R S := by
    have bank : s∈(bankRead inner N cap xs).support:=live
    obtain ⟨_,buf⟩:=bank_shape inner N cap xs s bank
    have bound (i : Fin j) : (r i).resident (s.branch i)≤S:=
      (child i).stored g integers _ (by rw [List.length_take];exact (Nat.min_le_right ..).trans size)
        (fun x hx=>valid x (List.mem_of_mem_take hx)) _ (reached_branch inner N cap xs s bank i)
    have sum : (∑i,(r i).resident (s.branch i))≤j*S:=
      (Finset.sum_le_sum (fun i _=>bound i)).trans_eq (by simp)
    have rows : s.buf.length≤cap:=by rw [buf,List.length_take];exact Nat.min_le_left ..
    change h+w+s.buf.length*R+_≤h+w+(cap+1)*R+j*S
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : s.buf.length≤cap+1)) _) sum
  refine ⟨ledger_start_law inner w sz grid setupScratch _ (fun i=>(child i).starts),?_,reached,?_⟩
  · intro a ha
    obtain ⟨s,c,p⟩:=ledger_start_resources inner w sz grid setupScratch S work P _ (fun i=>(child i).startCost) a ha
    have fixed : t+w+j*w=h+w:=by dsimp [h,bankHeader];omega
    change a.stored≤h+w+(cap+1)*R+j*S ∧ _ ∧ _
    rw [fixed] at s p
    exact ⟨by omega,c.trans (le_max_left _ _),p.trans (le_max_left _ _)⟩
  · intro g integers xs size valid s live x good
    have bank : s∈(bankRead inner N cap xs).support:=live
    have old:=reached g integers xs size.le valid s live
    have time:=(bank_shape inner N cap xs s bank).1
    let count:=fromNat w s.count
    let limit:=fromNat w cap
    have clock : val count=xs.length:=(fromNat_val _ _ (time ▸ size.trans countRoom)).trans time
    have fits : val count+1<2^w:=by rw [clock];omega
    let run:=dispatchBranch inner s x (fun i=>(r i).resident) (fun i=>(r i).step)
    let z:=ledgerStep inner limit count (fun i=>(grid i).result) s x R (reader.resident s) run
    obtain ⟨law,bound⟩:=active_bank_update inner N cap xs s bank x limit count (fun i=>(grid i).result)
      clock (fromNat_val _ _ capRoom) exactGrid fits R (reader.resident s) S work P
      (fun i=>(r i).resident) (fun i=>(r i).step)
      (fun i y hy=>(child i).stored g integers _ (by rw [List.length_take];exact (Nat.min_le_right ..).trans size.le)
        (fun x hx=>valid x (List.mem_of_mem_take hx)) _ hy)
      (fun i _ y hy=>(child i).receives g integers xs size valid y hy x good)
    constructor
    · change (z.map (withHeader h)).map MeteredChild.value=_
      rw [PMF.map_comp]
      exact law
    · intro a ha
      obtain ⟨y,hy,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp ha
      obtain ⟨mem,cost,peak⟩:=bound y hy
      refine ⟨?_,cost.trans (le_max_right _ _),?_⟩
      · change h+y.stored≤h+w+(cap+1)*R+j*S
        omega
      · apply le_trans _ (le_max_right _ _)
        change h+y.peak≤h+bankStoredLimit j w t cap R S+_+_+_
        omega

end MatchingPTAS.WeightBlocks
