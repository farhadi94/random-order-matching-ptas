import MatchingPTAS.WeightOrderedStream
import MatchingPTAS.WeightMeteredStream
import MatchingPTAS.WeightRouterArrivalPeak

/-! The outer interpreter retains the ordered key directory and processes
each original record once. Its time meter includes the child transitions,
gate evaluations, and bit transfers along that same realized path. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Resources

def routedLimit (b n : ℕ) := b*(b+Nat.log b n+1)
def outerResident (b B n S : ℕ) := routedLimit b n*S+routeStorage b B n
def outerArrival (b B n W : ℕ) :=
  42000*(routerScale b B n+1)^6+32*(routedLimit b n+b+1)^2*rowTransferBits B b n+routedLimit b n*(2*W)
def outerPeak (b B n S P : ℕ) := 2*routedLimit b n*(S+1)+S+P+routeStorageLimit b B n

def billedDispatch {n b : ℕ} (hb : 1<b) (A : Labeled n) (B S : ℕ) (resident : A.core.State → ℕ)
    (initial : PMF (MeteredChild A.core.State)) (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (s : OrderedDirectory b A.core.State) (x : Record n) :=
  (orderedDispatch hb A s x resident initial advance).map (fun z=>
    (⟨z.value,z.stored+routeStorage b B n,
       arrivalWork s.rows s.maximum x+tableAccesses s.keys s.maximum x*rowTransferBits B b n+z.work,
       s.keys.length*S+z.peak+s.keys.length+z.value.keys.length+routeStorage b B n⟩ : MeteredChild _))

theorem billed_dispatch {n b : ℕ} (hb : 1<b) (hn : 0<n) (G : GraphInput n) (B : ℕ)
    (fit : ∀x∈G.records,recordBound B x) (A : Labeled n) (resident : A.core.State → ℕ)
    (initial : PMF (MeteredChild A.core.State)) (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (S W P : ℕ) (child : RoutedChild (b:=b) A resident initial advance S W P)
    (xs : List (Record n)) (fromGraph : ∀y∈xs,y∈G.records) (count : xs.length<n*n)
    (x : Record n) (given : x∈G.records) :
    let M:=orderedMachine hb A resident initial advance
    ∀s∈(M.read M.start xs).support,
    let p:=billedDispatch hb A B S resident initial advance s x
    p.map MeteredChild.value=M.step s x ∧ childLimit p (outerResident b B n S) (outerArrival b B n W) (outerPeak b B n S P) := by
  intro M s hs p
  obtain ⟨same,_⟩:=ordered_stream hb G A resident initial advance S W P child xs fromGraph count.le
  have live : s.erase∈(run (rules n b) A.core.start (step A) xs).support:=by
    rw [←same];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩
  have sh:=shape_law _ _ _ xs s.erase live
  let d:=(serialUpdate b s.keys s.maximum x).result
  let unique:=(update_spec hb s.keys s.once s.maximum s.positive x).2.2.1
  let paid:=chargeDirectory A x s.rows d unique resident initial advance
  have costs:=arrival_directory_resources hb hn B xs (fun y hy=>fit y (fromGraph y hy)) x (fit x given)
    A s.erase sh s.keys rfl s.once resident initial advance S W P (fun k _=>
      (routed_child_step hb G A xs fromGraph count x given s.erase live s.keys s.once rfl resident initial advance S W P child k).2)
  constructor
  · dsimp only [p,billedDispatch]
    rw [PMF.map_comp]
    rfl
  · intro out hout
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hout
    have hp : childImage OrderedDirectory.erase z∈paid.support:=by
      dsimp only [paid]
      rw [←ordered_dispatch_project hb A s x resident initial advance]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    obtain ⟨st,pk,wk⟩:=costs (childImage OrderedDirectory.erase z) hp
    have eq:=(ordered_dispatch_keys hb A s x resident initial advance z hz).1
    exact ⟨Nat.add_le_add_right st _,wk,by change s.keys.length*S+z.peak+s.keys.length+z.value.keys.length+routeStorage b B n≤_;rw [eq];exact pk⟩

theorem paid_outer_stream {n b : ℕ} (hb : 1<b) (hn : 0<n) (G : GraphInput n) (B : ℕ)
    (fit : ∀x∈G.records,recordBound B x) (A : Labeled n) (resident : A.core.State → ℕ)
    (initial : PMF (MeteredChild A.core.State)) (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (S W P : ℕ) (child : RoutedChild (b:=b) A resident initial advance S W P)
    (xs : List (Record n)) (source : ∀x∈xs,x∈G.records) (size : xs.length≤n*n) :
    let M:=orderedMachine hb A resident initial advance
    let fixed:=routeStorage b B n
    let init:=PMF.pure (⟨(emptyDirectory b A.core.State),fixed,0,fixed⟩ : MeteredChild _)
    let p:=meteredRead M init (billedDispatch hb A B S resident initial advance) xs
    p.map MeteredChild.value=M.read M.start xs ∧
      childLimit p (outerResident b B n S) (xs.length*outerArrival b B n W)
        (outerResident b B n S+outerPeak b B n S P) := by
  intro M fixed init p
  let possible:=fun ys : List (Record n)=>ys.length≤n*n ∧ ∀y∈ys,y∈G.records
  have pastOK (ys) (x) (h:possible (ys++[x])) : possible ys:=by
    obtain ⟨len,ok⟩:=h
    simp only [List.length_append,List.length_singleton] at len
    exact ⟨by omega,fun y hy=>ok y (List.mem_append_left _ hy)⟩
  have step (ys) (x) (ok:possible (ys++[x])):=billed_dispatch hb hn G B fit A resident initial advance S W P child ys
    (pastOK ys x ok).2 (by have len:=ok.1;simp only [List.length_append,List.length_singleton] at len;omega) x (ok.2 x (by simp))
  have budget:=metered_read_run M init (billedDispatch hb A B S resident initial advance) possible pastOK
    (outerResident b B n S) (outerArrival b B n W) (outerPeak b B n S P) 0
    (PMF.pure_map ..) (by
      intro z hz
      obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hz
      change fixed≤routedLimit b n*S+fixed ∧ 0≤0 ∧ fixed≤(routedLimit b n*S+fixed)+_
      omega) step xs ⟨size,source⟩
  simpa only [Nat.zero_add] using budget

end MatchingPTAS.WeightBlocks
