import MatchingPTAS.WeightRunningWidthPrices
import MatchingPTAS.WeightOriginalPriceErasure

noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank
set_option allowUnsafeReducibility true in
attribute [local reducible] keepOriginal orderedMachine
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def wordCharge (a:InputFraction n) (v:ℕ) (z:MeteredChild α):MeteredChild α:=
  ⟨z.value,z.stored,a.convert.gates+4*a.width+2*v+z.work,max (13*a.width+5+2*v) (2*a.width+2*v+z.peak)⟩

private theorem word_lower (a:InputFraction n) (v:ℕ) {z y:MeteredChild α} (h:LowerPrice z y) :
    LowerPrice (wordCharge a v z) (wordCharge a v y) :=
  ⟨h.value,h.stored,Nat.add_le_add_left h.work _,max_le_max_left _ (Nat.add_le_add_left h.peak _)⟩

abbrev WordState (b : ℕ) (A : Labeled n) := OrderedDirectory b A.core.State×List (Record n)
abbrev SeenBank (b : ℕ) (A : Labeled n) := ℕ×PMF (MeteredChild (WordState b A))

def seenStep (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (S:ℕ) (c:ChildReader A)
    (s:SeenBank b A) (x:InputFraction n) : SeenBank b A :=
  let next:=(widenSeen s.1 x.width).result
  (next,s.2.bind (fun p=>(scanDispatch hb r sc ids next S c.resident c.start c.step p.value x.decoded).map
    (fun z=>seenArrival s.1 x.width p (wordCharge x v z))))

def seenPrefix (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (S:ℕ) (c:ChildReader A)
    (xs:List (InputFraction n)) : SeenBank b A :=
  xs.foldl (seenStep hb r sc ids S c) (0,(startOriginal (b:=b) (A:=A) 0).map seenStart)

/-- Every old original word and the just-arrived word fit the new
header. In particular the exact labels retained from this prefix can
be copied into the replacement rows at their indicated width. -/
theorem prefix_width (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (S:ℕ) (c:ChildReader A)
    (xs:List (InputFraction n)) :
    (seenPrefix hb r sc ids S c xs).1=(xs.map InputFraction.width).foldl max 0 := by
  induction xs using List.reverseRecOn with
  | nil=>rfl
  | append_singleton ys x ih=>
    have grow:seenPrefix hb r sc ids S c (ys++[x])=
        seenStep hb r sc ids S c (seenPrefix hb r sc ids S c ys) x:=by simp [seenPrefix]
    rw [grow]
    change (widenSeen (seenPrefix hb r sc ids S c ys).1 x.width).result=_
    rw [(widen_seen ..).1,ih]
    simp

theorem stream_prefix_fits (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (S:ℕ) (c:ChildReader A)
    (xs:List (InputFraction n)) :
    ∀x∈xs,recordBound (seenPrefix hb r sc ids S c xs).1 x.record := by
  have wide:∀y∈xs,y.width≤(xs.map InputFraction.width).foldl max 0:=by
    induction xs using List.reverseRecOn with
    | nil=>simp
    | append_singleton ys x ih=>
      intro y hy
      simp only [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rcases List.mem_append.mp hy with p | p
      · exact (ih y p).trans (le_max_left ..)
      · obtain rfl:=List.mem_singleton.mp p
        exact le_max_right ..
  intro x hx
  exact x.fits _ ((prefix_width hb r sc ids S c xs).symm ▸ wide x hx)

private theorem fixed_last (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (B S:ℕ) (c:ChildReader A)
    (ys:List (InputFraction n)) (x:InputFraction n) :
    readOriginalWords hb r sc ids B S c (ys++[x])=
      (readOriginalWords hb r sc ids B S c ys).bind (fun u=>
        (scanDispatch hb r sc ids B S c.resident c.start c.step u.value x.decoded).map
        (fun z=>followChild u (wordCharge x v z))) := by
  have append : readOriginalWords hb r sc ids B S c (ys++[x])=
      childThen (readOriginalWords hb r sc ids B S c ys) (fun s=>
        (scanDispatch hb r sc ids B S c.resident c.start c.step s x.decoded).map (wordCharge x v)):=by
    simp [readOriginalWords,inputRead,List.foldl_append] <;> rfl
  rw [append]
  unfold childThen
  apply congrArg (PMF.bind _)
  funext a
  rw [PMF.map_comp]
  rfl

theorem seen_prefix (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (S:ℕ) (c:ChildReader A)
    (xs:List (InputFraction n)) (B:ℕ) (fits:∀x∈xs,x.width≤B) :
    let seen:=seenPrefix hb r sc ids S c xs
    let fixed:=readOriginalWords hb r sc ids B S c xs
    seen.1≤B ∧ seen.2.map MeteredChild.value=fixed.map MeteredChild.value ∧
    ∀z∈seen.2.support,∃f∈fixed.support,WidthLedger B xs.length z f := by
  induction xs using List.reverseRecOn with
  | nil=>
    intro seen fixed
    let first:=fun p=>(⟨(emptyDirectory b A.core.State, ([]:List (Record n))),routeStorage b p n,0,routeStorage b p n⟩:MeteredChild _)
    change 0≤B ∧ _ ∧ _
    have low:LowerPrice (first 0) (first B):=first_lower (A:=A) (b:=b) B
    have beginEq: seen.2=PMF.pure (seenStart (first 0)):=by exact PMF.pure_map ..
    have priced: fixed=PMF.pure (first B):=rfl
    rw [beginEq,priced]
    refine ⟨Nat.zero_le _,by simp only [PMF.pure_map];rfl,?_⟩
    intro z hz
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨first B,(PMF.mem_support_pure_iff _ _).mpr rfl,WidthLedger.start low B⟩
  | append_singleton ys x ih=>
    intro seen fixed
    let prev:=seenPrefix hb r sc ids S c ys
    let base:=readOriginalWords hb r sc ids B S c ys
    let now:=(widenSeen prev.1 x.width).result
    let source:=fun p (s:WordState b A)=>scanDispatch hb r sc ids p S c.resident c.start c.step s x.decoded
    have prior:=ih (fun y hy=>fits y (List.mem_append_left _ hy))
    change prev.1≤B ∧ prev.2.map MeteredChild.value=base.map MeteredChild.value ∧ _ at prior
    obtain ⟨old,equal,receipts⟩:=prior
    have fresh:x.width≤B:=fits x (by simp)
    have nowOk:now≤B:=by dsimp [now];rw [(widen_seen ..).1];exact max_le old fresh
    have grown:seen=seenStep hb r sc ids S c prev x:=by simp [seen,seenPrefix,prev,List.foldl_append]
    have final:fixed=base.bind (fun a=>(source B a.value).map (fun z=>followChild a (wordCharge x v z))):=
      fixed_last hb r sc ids B S c ys x
    have law (p q) (samples:PMF (MeteredChild (WordState b A))) (wrap:MeteredChild (WordState b A)→MeteredChild (WordState b A)→MeteredChild (WordState b A))
        (value:∀s z,(wrap s z).value=z.value) :
        (samples.bind (fun a=>(source p a.value).map (wrap a))).map MeteredChild.value=
        (samples.map MeteredChild.value).bind (fun s=>(source q s).map MeteredChild.value):=by
      rw [PMF.map_bind,PMF.bind_map]
      apply congrArg (PMF.bind samples)
      funext a
      rw [PMF.map_comp]
      change (source p a.value).map (fun z=>(wrap a z).value)=(source q a.value).map MeteredChild.value
      simp only [value]
      exact dispatch_price_erasure hb r sc ids p q S c a.value x.decoded
    rw [grown,final]
    refine ⟨nowOk,?_,?_⟩
    · exact (law now B prev.2 (fun a z=>seenArrival prev.1 x.width a (wordCharge x v z)) (fun _ _=>rfl)).trans
        ((congrArg (fun m=>m.bind (fun s=>(source B s).map MeteredChild.value)) equal).trans
          (law B B base (fun a z=>followChild a (wordCharge x v z)) (fun _ _=>rfl)).symm)
    · intro y hy
      change y∈(prev.2.bind (fun s=>(source now s.value).map
          (fun z=>seenArrival prev.1 x.width s (wordCharge x v z)))).support at hy
      obtain ⟨a,ha,hafter⟩:=(PMF.mem_support_bind_iff _ _ _).mp hy
      obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hafter
      obtain ⟨f,hf,previous⟩:=receipts a ha
      obtain ⟨t,ht,lower⟩:=scanned_supported_lower hb r sc ids nowOk S c a.value x.decoded z hz
      have same : a.value=f.value:=previous.value
      refine ⟨followChild f (wordCharge x v t),?_,?_⟩
      · apply (PMF.mem_support_bind_iff _ _ _).mpr
        refine ⟨f,hf,(PMF.mem_support_map_iff _ _ _).mpr ⟨t,?_,rfl⟩⟩
        simpa only [←same] using ht
      · simpa only [List.length_append,List.length_singleton] using previous.arrive old fresh (word_lower x v lower)

end MatchingPTAS.WeightBlocks
