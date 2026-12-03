import MatchingPTAS.ResourceActualScore
import MatchingPTAS.ResourcePrices
import MatchingPTAS.CausalInnerSeries
import MatchingPTAS.CausalCallEligibility
import MatchingPTAS.CausalCallProgress

/-! # The executable local eligibility and price callback on a synthetic support

The fresh cutoff acts on the entire supplied support. Only after that step
do we select the earlier tagged records, remove the old censor endpoints
and reapply the original cutoff. The seed's noncrossing edges reserve their
endpoints; the local price graph uses crossing edges with two free endpoints.
-/
namespace MatchingPTAS.Resources
open Finset Improvement LocalPatterns OuterCut PriceRound
variable {n k cap b : ℕ}

structure TestRecipe (k b : ℕ) where
  oldCutoff : ℕ
  newCutoff : ℕ
  oldStart : ℕ
  oldCensor : Fin k
  cut : Fin b
  seedBits : List (Fin b)
  seedLimit : ℕ
  priceLimit : ℕ
  common : ℕ
  step : ℕ
  reg : ℕ
  penalty : ℕ
  iterations : ℕ
  tau : ℚ
  left : ℕ
  right : ℕ

def trimRows (S : Finset (Edge n)) (d : ℕ) := S.filter (fun e=>localDegree S e.lo≤d ∧ localDegree S e.hi≤d)
theorem trimRows_eq (S : Finset (Edge n)) (d : ℕ) : trimRows S d=trim S d := by
  simp [trimRows,trim,localDegree_eq]

def cutoffRecords (x : Finset (Edge n)) (rs : List (Record n)) :=
  (rs.filter (fun r=>decide (r.edge∈x))).toFinset

def earlier (boxes : Vector (Box (Record n) cap) k) (start : ℕ) (rs : Finset (Record n)) :=
  rs.filter (fun r=>(List.finRange k).any (fun j=>decide (j.val<start) && (knownTags boxes r)[j.val]))

theorem earlier_eq (boxes : Vector (Box (Record n) cap) k) (start : ℕ) (rs : Finset (Record n)) :
    earlier boxes start rs=CausalCall.markedEarlier boxes start rs := by
  ext r
  simp [earlier,CausalCall.markedEarlier,CausalCall.beforeHit,List.any_eq_true]

def physicalOld (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k) (box : Vector (Box (Record n) cap) k)
    (rows : List (Record n)) (fresh : Finset (Edge n)) :=
  clear cs[r.oldCensor.val] ((earlier box r.oldStart (cutoffRecords fresh rows)).image Record.edge)

def allowedEndpoint (s : Finset (Edge n)) (side : Fin n→Bool) (v : Fin n) : Bool :=
  (edgeArray s).all (fun e=>decide ((v=e.lo ∨ v=e.hi) → side e.lo≠side e.hi))

theorem allowedEndpoint_eq (M : Finset (Edge n)) (side : Fin n→Bool) (v : Fin n) :
    allowedEndpoint M side v=true ↔ v∈free M side := by
  classical
  have h : v∈free M side ↔ ∀e∈M,e.Incident v → side e.lo≠side e.hi :=
    ⟨fun hv=>(Finset.mem_filter.mp hv).2,fun hv=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  rw [h]
  simp [allowedEndpoint,List.all_eq_true,Edge.Incident]
  constructor <;> intro h e he <;> specialize h e he <;> tauto

def sampleView (fresh seed : Finset (Edge n)) (side : Fin n→Bool) :=
  fresh.filter (fun e=>decide (side e.lo≠side e.hi) && allowedEndpoint seed side e.lo && allowedEndpoint seed side e.hi)

theorem sampleView_eq (fresh seed : Finset (Edge n)) (side : Fin n→Bool) :
    sampleView fresh seed side=select fresh (free seed side) side := by
  ext e;simp [sampleView,select,allowedEndpoint_eq,and_assoc]

def markSide (χ : Vector (Finset (Fin n)) b) (j : Fin b) (v : Fin n) : Bool := decide (v∈χ[j.val])

def priceAnswer (r : TestRecipe k b) (units : Record n→ℕ) (χ : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (boxes : Vector (Box (Record n) cap) k)
    (rows : List (Record n)) (v : Fin n) (T : Finset (Edge n)) : Bool :=
  let w := retainedWeight (fun j : Fin k=>boxes[j.val]) units
  let side:=markSide χ r.cut
  let fresh:=trimRows T r.newCutoff
  let old:=trimRows (physicalOld r cs boxes rows fresh) r.oldCutoff
  let seed:=finiteOutput (edgeArray old) w r.seedLimit ∅ (r.seedBits.map (markSide χ))
  let B:=sampleView fresh seed side
  let price:=gridIter B w r.priceLimit r.common r.step r.reg r.penalty r.iterations v
  let h:=min (r.priceLimit:ℚ) ((((if side v then r.left else r.right):ℕ):ℚ)*r.tau)
  allowedEndpoint seed side v && decide ((price:ℚ)/((r.common:ℚ)^2)^r.iterations ≤ h)

def priceCallback (recipes : Fin k→TestRecipe k b) (units : Record n→ℕ)
    (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k) (box : Vector (Box (Record n) cap) k)
    (j : Fin k) (_stage : ℕ) (rows : List (Record n)) (v : Fin n) (T : Finset (Edge n)) : Bool :=
  priceAnswer (recipes j) units χ cs box rows v T

/-- Direct comparison with real price iterates and the outer seed.  This
identity is local to T and holds for all T, including empty support. -/
theorem priceAnswer_spec (r : TestRecipe k b) (unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n))
    (v : Fin n) (T : Finset (Edge n)) (qp : 0<r.common) :
    let w:=retainedWeight (fun j : Fin k=>boxes[j.val]) unit
    let side:=markSide χ r.cut
    let F0:=trim T r.newCutoff
    let H:=trim (physicalOld r cs boxes rows F0) r.oldCutoff
    let seed:=seedOutput H w r.seedLimit ∅ (r.seedBits.map (markSide χ))
    let B:=select F0 (free seed side) side
    let z:=Price.priceIterates B (fun e=>(w e:ℝ)) r.priceLimit ((r.step:ℝ)/r.common)
      ((r.reg:ℝ)/r.common) ((r.penalty:ℝ)/r.common) r.iterations
    priceAnswer r unit χ cs boxes rows v T=true ↔ v∈free seed side ∧
      z v≤min (r.priceLimit:ℝ) ((((if side v then r.left else r.right):ℕ):ℝ)*(r.tau:ℝ)) := by
  intro w side F0 H seed B z
  have seedEq : finiteOutput (edgeArray H) w r.seedLimit ∅ (r.seedBits.map (markSide χ))=seed := by
    rw [finiteOutput_eq,sparseOutput_eq _ _ _ _ ⟨Finset.empty_subset _,isMatching_empty⟩]
    have arr : (edgeArray H).toFinset=H := by ext e;simp
    rw [arr]
  have ze := congrFun (gridIter_eq B w r.priceLimit r.common r.step r.reg r.penalty qp r.iterations) v
  unfold priceAnswer
  simp only [trimRows_eq]
  change (allowedEndpoint (finiteOutput (edgeArray H) w r.seedLimit ∅ _) side v && _) = true ↔ _
  rw [seedEq];simp only [sampleView_eq, Bool.and_eq_true_iff,allowedEndpoint_eq,decide_eq_true_eq]
  apply and_congr_right'
  have ze' : z v=(gridIter B w r.priceLimit r.common r.step r.reg r.penalty r.iterations v:ℝ)/((r.common:ℝ)^2)^r.iterations := ze.symm
  rw [ze']
  let a : ℚ := (gridIter B w r.priceLimit r.common r.step r.reg r.penalty r.iterations v:ℚ)/((r.common:ℚ)^2)^r.iterations
  let h : ℚ := min (r.priceLimit:ℚ) ((((if side v then r.left else r.right):ℕ):ℚ)*r.tau)
  change a≤h ↔ _
  rw [←Rat.cast_le (K:=ℝ) (p:=a) (q:=h)]
  dsimp only [a,h]
  push_cast
  cases side v <;> rfl

/-- The categorical mask on a synthetic support agrees with the frozen
earlier reference even for labels first offered inside the reference window. -/
theorem physicalOld_correct (r : TestRecipe k b) (G : GraphInput n) (box : Vector (Box (Record n) cap) k)
    (votes : Record n→Vector Bool k) (d : ℕ) (prior tail rows : List (Record n)) (T : Finset (Edge n))
    (cs : Vector (Finset (Fin n)) k) (space : CausalCall.fits (CausalCall.votesOf votes) (CausalCall.bankOf box) prior)
    (fresh : ∀x∈prior,x∉sourceRows box) (later : ∀x∈tail,x∉sourceRows box ∧ x∉prior)
    (old : ∀x∈sourceRows box,x∈G.records) (input : ∀x∈prior++tail,x∈G.records)
    (sample : cutoffRecords T rows ⊆ (CausalCall.maskRows box (fun mask _=>CausalCall.beforeHit d mask)).toFinset ∪
      prior.toFinset.filter (fun x=>CausalCall.beforeHit d (votes x))) :
    physicalOld r cs (CausalCall.advance box votes prior) rows T =
      clear cs[r.oldCensor.val] (UnknownLength.edgeSet (CausalCall.tagged box votes r.oldStart (prior++tail).toFinset) ∩
        UnknownLength.edgeSet (cutoffRecords T rows)) := by
  rw [physicalOld,earlier_eq]
  exact CausalCall.train_then_read G box votes _ _ prior tail _ _ space fresh later old input sample

end MatchingPTAS.Resources
