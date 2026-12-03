import MatchingPTAS.WeightOrderedDirectory
import MatchingPTAS.WeightRoutedChildStep
import MatchingPTAS.WeightRouterTrajectory

/-! The directory order is carried by the running one-pass machine.
Conditional correctness of a bounded-integer reader on reached states
suffices for the joint law on every prefix of the original graph. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Resources

def orderedMachine {n b : ℕ} (hb : 1<b) (A : Labeled n) (resident : A.core.State → ℕ)
    (initial : PMF (MeteredChild A.core.State)) (advance : A.core.State → Record n → PMF (MeteredChild A.core.State)) :
    OnePass n where
  State:=OrderedDirectory b A.core.State
  start:=PMF.pure (emptyDirectory b A.core.State)
  step:=fun s x=>(orderedDispatch hb A s x resident initial advance).map MeteredChild.value
  finish:=fun s=>(machine b hb A).finish s.erase

theorem ordered_stream {n b : ℕ} (hb : 1<b) (G : GraphInput n) (A : Labeled n) (resident : A.core.State → ℕ)
    (initial : PMF (MeteredChild A.core.State)) (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (S W P : ℕ) (child : RoutedChild (b:=b) A resident initial advance S W P)
    (xs : List (Record n)) (source : ∀x∈xs,x∈G.records) (size : xs.length≤n*n) :
    let M:=orderedMachine hb A resident initial advance
    let prior:=M.read M.start xs
    prior.map OrderedDirectory.erase=run (rules n b) A.core.start (step A) xs ∧
      ∀s∈prior.support,s.keys=(routeInput b xs).keys ∧ s.maximum=(routeInput b xs).high := by
  let M:=orderedMachine hb A resident initial advance
  induction xs using List.reverseRecOn with
  | nil=>
    change (PMF.pure _).map OrderedDirectory.erase=PMF.pure _ ∧ _
    refine ⟨by rw [PMF.pure_map];rfl,?_⟩
    intro s hs
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hs
    exact ⟨rfl,rfl⟩
  | append_singleton ys x ih=>
    have small : ys.length<n*n:=by simp only [List.length_append,List.length_singleton] at size;omega
    have past (r) (hr:r∈ys) :=source r (List.mem_append_left _ hr)
    have present:=source x (by simp)
    obtain ⟨law,order⟩:=ih past small.le
    let p : PMF (OrderedDirectory b A.core.State):=M.read M.start ys
    have live (s) (hs:s∈p.support) : s.erase∈(run (rules n b) A.core.start (step A) ys).support:=by
      rw [←law];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩
    have exactStep (s) (hs:s∈p.support) : (M.step s x).map OrderedDirectory.erase=(machine b hb A).step s.erase x:=by
      change ((orderedDispatch hb A s x resident initial advance).map MeteredChild.value).map OrderedDirectory.erase=_
      rw [PMF.map_comp]
      apply ordered_dispatch_law
      intro k _
      exact (routed_child_step hb G A ys past small x present s.erase (live s hs) s.keys s.once rfl resident
        initial advance S W P child k).1
    have extend : M.read M.start (ys++[x])=p.bind (fun s=>M.step s x):=by rw [M.read_append];rfl
    change (M.read M.start (ys++[x])).map OrderedDirectory.erase=_ ∧ ∀s∈(M.read M.start (ys++[x])).support,_
    rw [extend]
    constructor
    · let go (s : OrderedDirectory b A.core.State) : PMF (OrderedDirectory b A.core.State):=
        (orderedDispatch hb A s x resident initial advance).map MeteredChild.value
      let tick (s : State (Key b) A.core.State) : PMF (State (Key b) A.core.State):=(machine b hb A).step s x
      let forget : OrderedDirectory b A.core.State → State (Key b) A.core.State:=OrderedDirectory.erase
      have keep : p.bind (fun s=>(go s).map forget)=p.bind (tick ∘ forget):=
        on_support_public p _ _ (fun s h=>exactStep s h)
      have changeLaw : (p.map forget).bind tick=(run (rules n b) A.core.start (step A) ys).bind tick:=
        congrArg (fun z : PMF (State (Key b) A.core.State)=>z.bind tick) law
      exact (PMF.map_bind p go forget).trans (keep.trans ((PMF.bind_map p forget tick).symm.trans
        (changeLaw.trans (run_append (rules n b) A.core.start (step A) ys x).symm)))
    · intro z hz
      obtain ⟨s,hs,hz'⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨out,seen,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz'
      have next:=ordered_dispatch_keys hb A s x resident initial advance out seen
      obtain ⟨keys,high⟩:=order s hs
      have eq : routeInput b (ys++[x])=observe (routeInput b ys) x:=by simp [routeInput,List.foldl_append]
      rw [eq]
      simpa only [keys,high,observe] using next

theorem ordered_machine_output {n b : ℕ} (hb : 1<b) (G : GraphInput n) (A : Labeled n)
    (resident : A.core.State → ℕ) (initial : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (S W P : ℕ) (child : RoutedChild (b:=b) A resident initial advance S W P) :
    (orderedMachine hb A resident initial advance).output G=(machine b hb A).output G := by
  let M:=orderedMachine hb A resident initial advance
  unfold OnePass.output
  apply on_support_public
  intro xs hx
  have perm:=(G.uniformOrder_support xs).mp hx
  have room : xs.length≤n*n := perm.length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  have law:=(ordered_stream hb G A resident initial advance S W P child xs
    (fun x h=>Finset.mem_toList.mp (perm.mem_iff.mp h)) room).1
  change (M.read M.start xs).bind (fun s=>(machine b hb A).finish s.erase)=_
  let p : PMF (OrderedDirectory b A.core.State):=M.read M.start xs
  exact (PMF.bind_map p OrderedDirectory.erase (machine b hb A).finish).symm.trans
    (congrArg (fun u=>u.bind (machine b hb A).finish) law)

end MatchingPTAS.WeightBlocks
