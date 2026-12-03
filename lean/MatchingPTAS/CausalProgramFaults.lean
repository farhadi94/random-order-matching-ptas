import MatchingPTAS.CausalSparseFreeze
import MatchingPTAS.CausalFaultOrder

/-! One prospective error for each physical price slot, indexed in the
same order as its first activation. The unused slots in a mark-only
group have an empty error event. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset PriceRound OuterCut Acquisition
open scoped Classical
variable {W : ℕ} {τ : ℚ}

def TuningInput.priceFault (t : TuningInput W τ) (I n cap m D : ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (w : Edge n→ℕ) (unit : Record n→ℕ) (r : ℕ) :
    let a:=t.program I n scoreDen
    Fin a.K→Set (Master n a.K cap a.B m D) :=
  let a:=t.program I n scoreDen
  let c:=a.code (cap:=cap) unit
  fun j=>let o:=(coords j).1
         Fin.cases ∅ (fun i:Fin I=>
           let u:=t.innerAt I o i
           freezeFault G c id (c.group j) j (u.design.stages n) (a.recipes j) w r (u.archive*r) u.slack) (coords j).2.1

theorem TuningInput.price_fault_at (t : TuningInput W τ) (I n cap m D : ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (w : Edge n→ℕ) (unit : Record n→ℕ) (r : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let c:=a.code (cap:=cap) unit
    let j:=assigned o i.val I (priceID p)
    let u:=t.innerAt I o i
    t.priceFault I n cap m D G id w unit r j=
      freezeFault G c id (c.group j) j (u.design.stages n) (a.recipes j) w r (u.archive*r) u.slack := by
  intro a c j u
  rw [show j=slotID o i.succ (priceID p) from ProgramRecipe.assigned_eq o i p]
  simp [priceFault,coords_slot,a,c,u]

theorem TuningInput.outer_fault_empty (t : TuningInput W τ) (I n cap m D : ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (w : Edge n→ℕ) (unit : Record n→ℕ) (r : ℕ)
    (o : Fin (outerRounds t.gain)) (p : Test W (τ:ℝ)) :
    t.priceFault I n cap m D G id w unit r (slotID o (0:Fin (I+1)) (priceID p))=∅ := by
  simp [priceFault,coords_slot]

abbrev RoundFault (O I : ℕ) := Unit ⊕ (Fin O ⊕ (Fin O ⊕ (Fin O × Fin I)))

def roundCost {O I : ℕ} (seedTime : Fin O→ℕ) : RoundFault O I→ℕ
  | .inl _=>1
  | .inr (.inl _)=>1
  | .inr (.inr (.inl o))=>seedTime o+2
  | .inr (.inr (.inr _))=>1

def TuningInput.errorCount (t : TuningInput W τ) (I : ℕ) :=
  let O:=outerRounds t.gain
  let K:=numSlots O I W τ
  K+∑i:RoundFault O I,roundCost (fun o=>(t.outerAt I o).seedTime) i

theorem TuningInput.fault_budget (t : TuningInput W τ) (I n level : ℕ) :
    let O:=outerRounds t.gain
    let K:=numSlots O I W τ
    let L:=Fintype.card (RoundFault O I)
    let x:=riskLog level n (t.errorCount I)
    let cost:=fun j : Fin (K+L)=>Fin.addCases (fun _=>1:Fin K→ℝ)
      (fun v:Fin L=>(roundCost (fun o=>(t.outerAt I o).seedTime) ((Fintype.equivFin (RoundFault O I)).symm v):ℝ)) j
    1+(n:ℝ)≤Real.exp x ∧ (∑j,cost j*Real.exp (-(x:ℝ)))≤Real.exp (-(level:ℝ)) := by
  intro O K L x cost
  apply risk_share (t.errorCount I) n level cost
  rw [show (∑j,cost j)=_ from Fin.sum_univ_add _]
  simp only [cost,Fin.addCases_left,Fin.addCases_right,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have reindex:=Equiv.sum_comp (Fintype.equivFin (RoundFault O I)).symm
    (fun v=>(roundCost (fun o=>(t.outerAt I o).seedTime) v:ℝ))
  rw [reindex]
  simp [errorCount,K,O]

end MatchingPTAS.CausalCall
