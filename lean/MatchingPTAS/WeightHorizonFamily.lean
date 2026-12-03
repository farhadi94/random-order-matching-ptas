import MatchingPTAS.WeightHorizonChoice
import MatchingPTAS.WeightHorizonStartupCost
import MatchingPTAS.WeightRouterEOFFair

/-! The bounded-integer reader used by the weight router prepares every
horizon once. It charges its binary decision and the capped horizon word
before initializing that particular sampler or buffer. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength

def initialBill (work scratch : ℕ) (a : MeteredChild α) : MeteredChild α :=
  ⟨a.value,a.stored,work+a.work,max scratch a.peak⟩

def paySetup {n : ℕ} {A : Labeled n} (r : ChildReader A) (work scratch : ℕ) : ChildReader A :=
  { r with start:=r.start.map (initialBill work scratch) }

theorem setup_paid {n b : ℕ} (A : Labeled n) (r : ChildReader A) (S W P work scratch : ℕ)
    (c : RoutedChild (b:=b) A r.resident r.start r.step S W P) :
    let q:=paySetup r work scratch
    RoutedChild (b:=b) A q.resident q.start q.step S (work+W) (max scratch P) := by
  intro q
  have wide:=c.enlarge A r le_rfl (show W≤work+W by omega) (le_max_right scratch P)
  refine ⟨?_,?_,wide.stored,wide.receives⟩
  · change (r.start.map _).map MeteredChild.value=_
    rw [PMF.map_comp]
    exact c.starts
  · intro out h
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp h
    obtain ⟨st,bill,area⟩:=c.startCost z hz
    exact ⟨st,Nat.add_le_add_left bill _,max_le_max_left _ area⟩

/-- Public size, cutoff and horizon words are supplied by the integer
initializers. The child bounds in this composition run over all capped
guesses, including those which will not be completed. -/
theorem family_reader {n b w t v : ℕ} (threshold L E cap R H S W P : ℕ)
    (factor : ℝ) (up : 1<factor) (size : WithGates (Word t))
    (grid : Fin (bankSize n factor) → WithGates (Word w))
    (right : ∀i,val (grid i).result=LengthGrid.lengthAt factor i.val)
    (space : n*n<2^w) (bankRoom : cap<2^w)
    (cut : Word v) (cutEq : val cut=2*n*threshold) (maximum : Word v) (top : val maximum=n*n)
    (guess : Fin (bankSize n factor) → Word v) (value : ∀i,val (guess i)=val (grid i).result)
    (big : ℕ → Labeled n) (long : ∀N,N≤n*n → ChildReader (big N))
    (small : ChildReader (bufferedBranch n (2*n*threshold) L (b^b)))
    (shortCost : RoutedChild (b:=b) _ small.resident small.start small.step S W P)
    (longCost : ∀N (h:N≤n*n),RoutedChild (b:=b) _ (long N h).resident (long N h).start (long N h).step S W P) :
    let j:=bankSize n factor
    let A:=polyUnknown (byHorizon n threshold L (b^b) big) factor up cap E (b^b)
    let init:=size.gates+(∑i,(grid i).gates)+(t+w+j*w)
    ∃r : ChildReader A,RoutedChild (b:=b) A r.resident r.start r.step
      (bankStoredLimit j w t cap R S) (bankWorkLimit j w cap R (16*v+W) init)
      (bankPeakLimit j w t cap R S (max (12*v+3) P) H) := by
  intro j A init
  let N:=fun i : Fin j=>LengthGrid.lengthAt factor i.val
  let branch:=fun i=>byHorizon n threshold L (b^b) big (N i)
  let picked:=fun i : Fin j=>chooseReader threshold L (b^b) (N i) big cut (guess i) maximum cutEq
    ((value i).trans (right i)) top small long
  let physical:=fun i : Fin j=>paySetup (picked i) (chooseHorizon cut (guess i) maximum).gates (12*v+3)
  have bounded (i : Fin j) : RoutedChild (b:=b) (branch i) (physical i).resident (physical i).start (physical i).step
      S (16*v+W) (max (12*v+3) P):=by
    have chosen:=choose_reader_cost (b:=b) threshold L (b^b) (N i) big cut (guess i) maximum cutEq
      ((value i).trans (right i)) top small long S W P shortCost longCost
    have ok:=setup_paid (b:=b) (branch i) (picked i) S W P (chooseHorizon cut (guess i) maximum).gates (12*v+3) chosen
    change RoutedChild _ _ _ _ _ _ _ at ok
    rw [(choose_horizon cut (guess i) maximum).2.2] at ok
    simpa only [physical,paySetup,(choose_horizon cut (guess i) maximum).2.2] using ok
  let r:=bankReader branch N (selectedIndex n factor up) cap E (b^b) R H size grid physical
  exact ⟨r,bank_reader_cost branch N (selectedIndex n factor up) cap E (b^b) R H S (16*v+W) (max (12*v+3) P)
    size grid space bankRoom right physical bounded⟩

end MatchingPTAS.WeightBlocks
