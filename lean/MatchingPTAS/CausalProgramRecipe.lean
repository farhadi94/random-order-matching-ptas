import MatchingPTAS.CausalColorSlots
import MatchingPTAS.ResourcePriceTest
import MatchingPTAS.ResourceGeometricCopy
import MatchingPTAS.CausalScheduledSuccess

/-! The known-length copy and its analytical observations use one indexing
scheme. Every price pair has one physical slot, and every outer marker
has its own mark-only group. Parameters here are numerical constants
chosen before seeing the input. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources PriceRound
variable {n cap O I W : ℕ} {τ : ℚ}

abbrev binWidth (W : ℕ) (τ : ℚ) := ⌈(W:ℝ)/(τ:ℝ)⌉₊+1
abbrev priceSlots (W : ℕ) (τ : ℚ) := binWidth W τ * binWidth W τ
abbrev numSlots (O I W : ℕ) (τ : ℚ) := O*(I+1)*priceSlots W τ

def priceID (p : Test W (τ:ℝ)) : Fin (priceSlots W τ) := finProdFinEquiv p

def coords (j : Fin (numSlots O I W τ)) : Fin O × Fin (I+1) × Test W (τ:ℝ) :=
  let xy:=finProdFinEquiv.symm j
  let ab:=finProdFinEquiv.symm xy.1
  (ab.1,ab.2,finProdFinEquiv.symm xy.2)

theorem coords_slot (o : Fin O) (a : Fin (I+1)) (p : Test W (τ:ℝ)) :
    coords (slotID o a (priceID p))=(o,a,p) := by
  have enc : slotID o a (priceID p)=finProdFinEquiv (finProdFinEquiv (o,a),priceID p) := by
    apply Fin.ext
    simp only [slotID,epoch,finProdFinEquiv_apply_val]
    ring
  rw [enc]
  simp only [coords,priceID,Equiv.symm_apply_apply]

structure ProgramRecipe (O I W : ℕ) (τ : ℚ) where
  nonempty : 0<O
  oldDegree : Fin O → ℕ
  seedTime : Fin O → ℕ
  seedLimit : Fin O → ℕ
  newDegree : Fin O → Fin (I+1) → ℕ
  priceTime : ℕ → ℕ
  geometry : Fin O → Fin (I+1) → Geometry
  kernel : Fin O → Fin (I+1) → Test W (τ:ℝ) → ScoreKernel
  decoderRadius : ℕ

namespace ProgramRecipe
variable (a : ProgramRecipe O I W τ)
abbrev K (_ : ProgramRecipe O I W τ) := numSlots O I W τ
abbrev B (a : ProgramRecipe O I W τ) := colorCount a.seedTime

def first (o : Fin O) (s : Fin (I+1)) : Fin (numSlots O I W τ) :=
  groupID (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) o s

def cut (o : Fin O) : Fin a.B := colorSlot a.seedTime o (Fin.last (a.seedTime o))
def bits (o : Fin O) : List (Fin a.B) := (List.finRange (a.seedTime o)).map (fun j=>colorSlot a.seedTime o j.castSucc)

def qthresh (i : Grid W (τ:ℝ)) : ℚ := min (W:ℚ) ((i.val:ℚ)*τ)
def toll (j : Fin a.K) : ℚ :=
  let p:=(coords j).2.2
  qthresh p.1+qthresh p.2+4*τ

def baseTest (j : Fin a.K) : TestRecipe a.K a.B :=
  let c:=coords j
  { oldCutoff:=a.oldDegree c.1, newCutoff:=0, oldStart:=(first (W:=W) (τ:=τ) c.1 (0:Fin (I+1))).val
    oldCensor:=first (W:=W) (τ:=τ) c.1 (0:Fin (I+1)), cut:=a.cut c.1,seedBits:=a.bits c.1
    seedLimit:=a.seedLimit c.1,priceLimit:=0,common:=1,step:=0,reg:=0,penalty:=0,iterations:=0
    tau:=τ,left:=c.2.2.1.val,right:=c.2.2.2.val }

def recipes (j : Fin a.K) : TestRecipe a.K a.B :=
  let c:=coords j
  let d:=a.newDegree c.1 c.2.1
  installGrid (a.baseTest j) W d τ (a.priceTime d)

def edgeTest (χ : Vector (Finset (Fin n)) a.B) (j : Fin a.K) (x : Record n) : Bool :=
  routePrice (fun q=>a.cut (coords q).1) a.toll χ j x

def baseCode (units : Record n→ℕ) : CopyCode n a.K cap a.B :=
  { group:=id, ref:=fun _ _ _=>false, candidate:=fun _ _ _ _=>false
    originalRate:=fun _=>0, referenceRate:=fun _ _=>0, prefixRates:=fun _ _=>0
    degreeLimit:=fun _ _=>0, score:=fun _ _ _ _ _ _ _=>0,units:=units
    radius:=a.decoderRadius,weightBound:=W }

def code (units : Record n→ℕ) : CopyCode n a.K cap a.B :=
  let base:=configured (priceSlots W τ) (a.baseCode units) a.edgeTest
  configuredCode base (fun j=>a.geometry (coords j).1 (coords j).2.1)
    (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2) (priceCallback a.recipes units)

def obs : Extraction a.K a.B :=
  let o : ℕ→Fin O:=fun j=>⟨j%O,Nat.mod_lt _ a.nonempty⟩
  let s : ℕ→Fin (I+1):=fun j=>⟨min (j+1) I,Nat.lt_succ_of_le (min_le_right _ _)⟩
  { outerGroup:=fun j=>first (o j) (0:Fin (I+1)), innerGroup:=fun j i=>first (o j) (s i)
    outerDegree:=fun j=>a.oldDegree (o j),seedLength:=fun j=>a.seedLimit (o j)
    seedBits:=fun j=>a.bits (o j),sideBit:=fun j=>a.cut (o j)
    innerDegree:=fun j i=>a.newDegree (o j) (s i) }

theorem observations (o : Fin O) (i : Fin I) :
    a.obs.outerGroup o.val=first o (0:Fin (I+1)) ∧ a.obs.innerGroup o.val i.val=first o i.succ ∧
    a.obs.outerDegree o.val=a.oldDegree o ∧ a.obs.seedLength o.val=a.seedLimit o ∧
    a.obs.seedBits o.val=a.bits o ∧ a.obs.sideBit o.val=a.cut o ∧
    a.obs.innerDegree o.val i.val=a.newDegree o i.succ := by
  have outer : (⟨o.val%O,Nat.mod_lt _ a.nonempty⟩:Fin O)=o:=Fin.ext (Nat.mod_eq_of_lt o.isLt)
  have inside : (⟨min (i.val+1) I,Nat.lt_succ_of_le (min_le_right _ _)⟩:Fin (I+1))=i.succ:=
    Fin.ext (min_eq_left i.isLt)
  simp only [obs,outer,inside,and_self]

theorem assigned_eq (o : Fin O) (i : Fin I) (p : Test W (τ:ℝ)) :
    assigned o i.val I (priceID p)=slotID o i.succ (priceID p) := by
  have inside : (⟨min (i.val+1) I,Nat.lt_succ_of_le (min_le_right _ _)⟩:Fin (I+1))=i.succ:=
    Fin.ext (min_eq_left i.isLt)
  unfold assigned
  rw [inside]

theorem routing (unit : Record n→ℕ) (o : Fin O) (i : Fin I) (p : Test W (τ:ℝ))
    (χ : Vector (Finset (Fin n)) a.B) (bits : Vector Bool a.K) (x : Record n) :
    let cfg:=a.code (cap:=cap) unit
    let j:=assigned o i.val I (priceID p)
    cfg.group j=first o i.succ ∧ cfg.ref (first o i.succ) bits x=beforeHit (first (W:=W) (τ:=τ) o i.succ).val bits ∧
    cfg.candidate χ j bits x=((!beforeHit (first (W:=W) (τ:=τ) o i.succ).val bits) &&
      decide (cutBit χ (a.cut o) x.edge.lo≠cutBit χ (a.cut o) x.edge.hi ∧
        qthresh p.1+qthresh p.2+4*τ≤x.weight)) := by
  intro cfg j
  rw [show j=slotID o i.succ (priceID p) from assigned_eq o i p]
  have group:=chronological_groups (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) o i.succ (priceID p)
  refine ⟨group,rfl,?_⟩
  change ((!beforeHit _ bits) && a.edgeTest χ _ x)=_
  rw [show startSlot (priceSlots W τ) (slotID o i.succ (priceID p))=first o i.succ from group]
  simp [edgeTest,toll,routePrice,coords_slot]

theorem grid_toll (o : Fin O) (i : Fin I) (p : Test W (τ:ℝ)) :
    (a.toll (assigned o i.val I (priceID p)):ℝ)=threshold W (τ:ℝ) p.1+threshold W (τ:ℝ) p.2+4*(τ:ℝ) := by
  simp [assigned_eq,toll,coords_slot,qthresh,threshold]

end ProgramRecipe
end MatchingPTAS.CausalCall
