import MatchingPTAS.WeightRunningWidthLedger
import MatchingPTAS.WeightRouterScannedPath
import MatchingPTAS.WeightMeteredHorizonBank

/-! Pricing the same original record at two different sufficient widths
uses the same sample of the child transition, including every retry. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank

private theorem route_price {b n l u:ℕ} (leq:l≤u) : routeStorage b l n≤routeStorage b u n:=by
  simp only [routeStorage,routingTableBits,arithmeticWidth,slotBits,power_width,offsetWidth]
  gcongr

private def billedRow {n b} {A:Labeled n} (price S : ℕ) (s : OrderedDirectory b A.core.State) (x : Record n)
    (z : MeteredChild (OrderedDirectory b A.core.State)) : MeteredChild (OrderedDirectory b A.core.State) :=
  ⟨z.value,z.stored+routeStorage b price n,
    arrivalWork s.rows s.maximum x+tableAccesses s.keys s.maximum x*rowTransferBits price b n+z.work,
    s.keys.length*S+z.peak+s.keys.length+z.value.keys.length+routeStorage b price n⟩

private theorem billed_lower {n b} {A:Labeled n} {l u : ℕ} (leq:l≤u) (S : ℕ) (s : OrderedDirectory b A.core.State) (x : Record n)
    (z : MeteredChild (OrderedDirectory b A.core.State)) :
    LowerPrice (billedRow (A:=A) l S s x z) (billedRow (A:=A) u S s x z) := by
  have mac:=route_price (b:=b) (n:=n) leq
  have traffic : rowTransferBits l b n≤rowTransferBits u b n:=by dsimp only [rowTransferBits,slotBits];gcongr
  exact ⟨rfl,Nat.add_le_add_left mac _,Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ traffic) _) _,Nat.add_le_add_left mac _⟩

private theorem scanned_lower {n b v} {A:Labeled n} {D:ChildArrayDecoder A} (r:ResidentPlan D)
    (sc:ResidentScan r) (ids:n≤2^v) {l u : ℕ} (leq:l≤u) (s:List (Record n)) (x:Record n)
    {a f:MeteredChild (OrderedDirectory b A.core.State)} (same:LowerPrice a f) :
    LowerPrice (scannedAttribute r sc ids l s x a) (scannedAttribute r sc ids u s x f) := by
  obtain ⟨eq,st,work,peak⟩:=same
  unfold scannedAttribute
  simp only [eq]
  constructor
  · rfl
  · dsimp only [attributeStored];gcongr
  · dsimp only [attributeTransfers];gcongr
  · dsimp only [attributeSpace];gcongr

theorem scanned_supported_lower {n b v} {A:Labeled n} {D:ChildArrayDecoder A} (hb:1<b)
    (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) {l u:ℕ} (leq:l≤u) (S:ℕ)
    (c:ChildReader A) (s:OrderedDirectory b A.core.State×List (Record n)) (x:Record n) :
    let atPrice:=fun p=>scanDispatch hb r sc ids p S c.resident c.start c.step s x
    ∀a∈(atPrice l).support,∃f∈(atPrice u).support, LowerPrice a f := by
  intro atPrice a ha
  let raw:=orderedDispatch hb A s.1 x c.resident c.start c.step
  let go:=fun p=>fun z=>scannedAttribute r sc ids p s.2 x (billedRow (A:=A) p S s.1 x z)
  have eq (p) : atPrice p=raw.map (go p):=by simp only [atPrice,scanDispatch,billedDispatch,PMF.map_comp];rfl
  rw [eq] at ha
  obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp ha
  refine ⟨go u z,?_,scanned_lower r sc ids leq s.2 x (billed_lower leq S s.1 x z)⟩
  rw [eq];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩

theorem finish_lower {n b v} {A:Labeled n} {D:ChildArrayDecoder A} (f:ReturnSource D (b^b))
    (reader:JobReader f) (ids:n≤2^v) {l u:ℕ} (leq:l≤u) (s:OrderedDirectory b A.core.State×List (Record n)) :
    LowerPrice (physicalFinish f reader ids l s) (physicalFinish f reader ids u s) := by
  have transfer : ReportArrays.transferWidth b l n v≤ReportArrays.transferWidth b u n v:=by
    simp only [ReportArrays.transferWidth,power_width];gcongr
  have table : trueTableTraffic b n l v s.2.length≤trueTableTraffic b n u v s.2.length:=by
    dsimp only [trueTableTraffic];gcongr
  have arith : arithmeticWidth b l (indexBits n)≤arithmeticWidth b u (indexBits n):=by
    simp only [arithmeticWidth,power_width,offsetWidth];gcongr
  constructor
  · rfl
  · exact le_rfl
  · dsimp only [physicalFinish];gcongr
  · dsimp only [physicalFinish,finishBits,ReportArrays.outerBitsLimit,attributeStored];gcongr

theorem first_lower {n b} {A:Labeled n} (B:ℕ) :
    let first:=fun p=>(⟨(emptyDirectory b A.core.State, ([]:List (Record n))),routeStorage b p n,0,routeStorage b p n⟩:MeteredChild _)
    LowerPrice (first 0) (first B) := by
  intro first
  exact ⟨rfl,route_price (Nat.zero_le _),le_rfl,route_price (Nat.zero_le _)⟩

end MatchingPTAS.WeightBlocks
