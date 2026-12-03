import MatchingPTAS.WeightRouterScannedPath
import MatchingPTAS.WeightInputCompletion
import MatchingPTAS.WeightMeteredHorizonBank

/-! Original binary input records are normalized one at a time and passed
to the router that retains their weights. The precision parameter affects
the cost estimate only. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank
variable {n b v : ℕ} {A : Labeled n} {D : ChildArrayDecoder A}

def startOriginal (B : ℕ) : PMF (MeteredChild (OrderedDirectory b A.core.State × List (Record n))) :=
  let fixed:=routeStorage b B n
  PMF.pure ⟨(emptyDirectory b A.core.State,[]),fixed,0,fixed⟩

def readOriginalWords (hb : 1<b) (r : ResidentPlan D) (sc : ResidentScan r) (ids : n≤2^v) (B S : ℕ)
    (c : ChildReader A) (xs : List (InputFraction n)) :=
  inputRead (orderedOriginal hb r c.resident c.start c.step) v (startOriginal B)
    (scanDispatch hb r sc ids B S c.resident c.start c.step) xs

theorem read_original_words (hb : 1<b) (hn : 0<n) (r : ResidentPlan D) (sc : ResidentScan r) (ids : n≤2^v)
    (B S W P : ℕ) (G : GraphInput n) (fit : ∀x∈G.records,recordBound B x)
    (c : ChildReader A) (child : RoutedChild (b:=b) A c.resident c.start c.step S W P)
    (xs : List (InputFraction n)) (width : ∀a∈xs,a.width≤B)
    (source : ∀x∈xs.map InputFraction.record,x∈G.records) (size : xs.length≤n*n) :
    let m:=routedLimit b n*r.limit
    let charge:=gatherLimit b n v sc.headers m
    let O:=orderedOriginal hb r c.resident c.start c.step
    let run:=readOriginalWords hb r sc ids B S c xs
    run.map MeteredChild.value=O.read O.start (xs.map InputFraction.record) ∧
    childLimit run (originalResident b B n S v m) (xs.length*(inputWork B v+(originalArrival b B n W v m+charge)))
      (originalResident b B n S v m+(13*B+5+2*v)+(originalPeak b B n S P v m+charge+gatherUnit b v)) := by
  intro m charge O run
  let fixed:=routeStorage b B n
  let ok:=fun ys : List (Record n)=>ys.length≤n*n ∧ ∀x∈ys,x∈G.records
  have closed (ys) (x) (both:ok (ys++[x])) : ok ys:=by
    obtain ⟨len,src⟩:=both
    simp only [List.length_append,List.length_singleton] at len
    exact ⟨by omega,fun y hy=>src y (List.mem_append_left _ hy)⟩
  have lim : fixed≤originalResident b B n S v m:=by
    unfold originalResident outerResident;dsimp only [fixed];omega
  have first : (startOriginal (A:=A) (b:=b) B).map MeteredChild.value=O.start:=by
    change (PMF.pure _).map _=(PMF.pure _).map _
    simp only [PMF.pure_map]
    change _=(PMF.pure (emptyDirectory b A.core.State)).map (fun s=>(s, []))
    rw [PMF.pure_map]
  have startup : childLimit (startOriginal (A:=A) (b:=b) B) (originalResident b B n S v m) 0 fixed:=by
    intro z hz;obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨lim,le_rfl,le_rfl⟩
  have stages (ys) (e) (good:ok (ys++[e])):=scanned_step hb hn r sc ids G B fit c.resident c.start c.step S W P child
    ys (closed ys e good).2 (by have len:=good.1;simp only [List.length_append,List.length_singleton] at len;omega)
    e (good.2 e (by simp))
  have data:=input_read_cost O v (startOriginal B) (scanDispatch hb r sc ids B S c.resident c.start c.step) ok closed
    (originalResident b B n S v m) (originalArrival b B n W v m+charge) (originalPeak b B n S P v m+charge+gatherUnit b v) 0 fixed B
    first startup stages xs ⟨by simpa using size,source⟩ width
  have floor : fixed≤originalResident b B n S v m+(13*B+5+2*v)+(originalPeak b B n S P v m+charge+gatherUnit b v):=by omega
  simpa only [run,readOriginalWords,O,Nat.zero_add,max_eq_right floor] using data

end MatchingPTAS.WeightBlocks
