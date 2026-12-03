import MatchingPTAS.CausalProgramRecipe
import MatchingPTAS.CausalCommandPlan
import MatchingPTAS.ResourceFrameGuard

/-! The same instance runs the command scheduler and the known-length
copy. Its extracted data feed the numbered price-round inequalities. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PriceRound OuterCut UnknownLength
variable {n cap O I W : ℕ} {τ : ℚ}

namespace ProgramRecipe
variable (a : ProgramRecipe O I W τ)
def spec (j : Fin a.K) := a.geometry (coords j).1 (coords j).2.1
def schedule := CausalCommandPlan.program I (priceSlots W τ)
  (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)

theorem schedule_order : a.schedule.map Prod.fst=
    windows I (priceSlots W τ) (fun j=>(a.spec j).stages) :=
  CausalCommandPlan.program_projection ..

def run (N width : ℕ) (unit : Record n→ℕ) : OnePass n :=
  knownCopy (cap:=cap) (a.code unit) (physicalColors n a.seedTime) (frameGuard width) (drawPlan N a.schedule)

def law (width : ℕ) (unit : Record n→ℕ) (G : GraphInput n) (r : ℝ) :=
  traceSampleLaw (cap:=cap) (a.code unit) (physicalColors n a.seedTime) (frameGuard width) a.schedule G a.obs r

theorem causal_candidates (unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) a.B) :
    readsEarlier (((a.code unit : CopyCode n a.K cap a.B)).candidate χ) :=
  configured_earlier (priceSlots W τ) (a.baseCode (cap:=cap) unit) a.edgeTest χ

theorem callback (hW : 0<W) (hτ : 0<τ) (unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) a.B)
    (cs : Vector (Finset (Fin n)) a.K) (boxes : Vector (Box (Record n) cap) a.K)
    (rows : List (Record n)) (T : Finset (Edge n)) (v : Fin n) (o : Fin O) (i : Fin I)
    (p : Test W (τ:ℝ)) (s : InnerSeries n a.K cap W)
    (side : s.side=markSide χ (a.cut o)) (tape : s.zs=(a.bits o).map (markSide χ))
    (oldD : s.d=a.oldDegree o) (L : s.L=a.seedLimit o)
    (newD : s.degree i.val=a.newDegree o i.succ)
    (fresh : LocalPatterns.trim T (s.degree i.val)=(s.data hW i.val).K₀)
    (old : physicalOld (a.baseTest (assigned o i.val I (priceID p))) cs boxes rows (LocalPatterns.trim T (s.degree i.val))=
      clear s.X (s.H ∩ (s.data hW i.val).K₀))
    (weights : ∀e∈(s.data hW i.val).K₀,retainedWeight (fun j : Fin a.K=>boxes[j.val]) unit e=s.w e) :
    priceCallback a.recipes unit χ cs boxes (assigned o i.val I (priceID p)) 0 rows v T=
      vertexTest (s.data hW i.val) (τ:ℝ) p (testPrices s hW (τ:ℝ) a.priceTime i.val) v := by
  let j:=assigned o i.val I (priceID p)
  have ix : coords j=(o,i.succ,p):=by change coords (assigned o i.val I (priceID p))=_;rw [assigned_eq,coords_slot]
  have re : a.recipes j=installGrid (a.baseTest j) W (s.degree i.val) τ (a.priceTime (s.degree i.val)):=by
    unfold recipes;rw [ix,newD]
  change priceAnswer (a.recipes j) unit χ cs boxes rows v T=_
  rw [re]
  apply series_callback _ hW _ hτ a.priceTime _ p _ _ _ _ _ _ _ _ _ _ _ _ _ _ fresh old weights
  all_goals simp only [baseTest,assigned_eq,coords_slot]
  · exact side.symm
  · exact tape.symm
  · exact oldD.symm
  · exact L.symm

end ProgramRecipe

theorem recipe_success (ε κ β : ℝ) (W : ℕ) (τ : ℚ) (hW : 0<W) (he : 0<ε) (hs : ε≤1/2)
    (hk : 0<κ) (ht : 0<(τ:ℝ)) (ht' : (τ:ℝ)≤1/32) (hb : 0<β) (fit : 256*(τ:ℝ)≤κ) :
    let I:=roundCount W (τ:ℝ) β
    let O:=outerRounds κ
    ∃L : ℕ,∃T : ℕ→ℕ,∃ξ : ℝ→ℝ,(∀C,0≤C→0<ξ C) ∧
    ∀(C : ℕ→ℝ), (∀o : Fin O,0≤C o.val) →
    ∀ (a : ProgramRecipe O I W τ) (_ : a.decoderRadius=L) (_ : a.priceTime=T) {n cap : ℕ}
      (G : GraphInput n) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
      (_ : ∀e∈G.edges,G.w e=(w e:ℚ)) (unit : Record n→ℕ) (_ : ∀x∈G.records,unit x=w x.edge)
      (width : ℕ) (r : ℝ) (δ : CallFailure O I W (τ:ℝ)→ℝ),
      let E:=fun z=>physicalFailure G w bounds (optimumMatching G.edges (fun e=>(w e:ℚ)))
        ε κ (τ:ℝ) β (C (failureOuter z)) (ξ (C (failureOuter z))) hW a.priceTime priceID z
      (∀z,((a.law (cap:=cap) width unit G r).toOuterMeasure (E z)).toReal≤δ z) →
      1-∑z,δ z≤((a.run (cap:=cap) G.records.card width unit).successProbability G (2*ε)).toReal := by
  intro I O
  obtain ⟨L,T,ξ,positive,old⟩:=scheduled_success ε κ (τ:ℝ) β W hW he hs hk ht ht' hb fit
  refine ⟨L,T,ξ,positive,?_⟩
  intro C hC a rL rT n cap G w bound phys unit units width r δ E good
  refine old C hC G w bound phys priceID (a.code unit) (physicalColors n a.seedTime)
    (frameGuard width) a.schedule a.obs r δ rL rfl units ?_
  intro z
  have bounded:=good z
  change ((traceSampleLaw (a.code (cap:=cap) unit) (physicalColors n a.seedTime) (frameGuard width) a.schedule G a.obs r).toOuterMeasure
    (physicalFailure G w bound (optimumMatching G.edges (fun e=>(w e:ℚ))) ε κ (τ:ℝ) β (C (failureOuter z)) (ξ (C (failureOuter z))) hW a.priceTime priceID z)).toReal≤δ z at bounded
  rw [rT] at bounded
  exact bounded

end MatchingPTAS.CausalCall
