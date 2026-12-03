import MatchingPTAS.CausalTunedDuration
import MatchingPTAS.SamplingMarkedKernel

/-! The actual tuned program uses the acquisition design's dyadic rates,
increment and finite score table at its assigned numbered slot. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition Concentration LocalPatterns PriceRound OuterCut

private theorem first_coords {O I W : ℕ} {τ : ℚ} (o : Fin O) (i : Fin (I+1)) :
    (coords (ProgramRecipe.first (W:=W) (τ:=τ) o i)).1=o ∧
    (coords (ProgramRecipe.first (W:=W) (τ:=τ) o i)).2.1=i := by
  let z : Fin (priceSlots W τ):=⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
  let p : Test W (τ:ℝ):=finProdFinEquiv.symm z
  have code : priceID p=z:=Equiv.apply_symm_apply finProdFinEquiv z
  have idx : ProgramRecipe.first (W:=W) (τ:=τ) o i=slotID o i (priceID p) := by rw [code];rfl
  rw [idx,coords_slot];exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
theorem tuned_increment {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let Y:=t.innerAt I o i
    let g:=Y.design
    let K:=(1+2*Y.degree)^Y.radius*Y.degree
    ∀(unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) a.B) (cs : Vector (Finset (Fin n)) a.K)
      (box : Vector (Box (Record n) cap) a.K) (rows : List (Record n))
      (rule : Fin n→Finset (Edge n)→ℚ) (l : ℕ), l<g.stages n →
    let cfg:=trainingConfig g.par Y.radius Y.degree rule (g.level n) (g.size n) (g.degree n)
    (a.code (cap:=cap) unit).degreeLimit j l=cfg.degreeLimit l ∧
      ∀v : Fin n,((∀S⊆(rows.map Record.edge).toFinset,
        cfg.score v S=rawScore g.par.polynomial
          (fun Q=>if priceAnswer (a.recipes j) unit χ cs box rows v Q then 1 else 0) K S^2) →
       (a.code unit).score χ cs box j l rows v=cfg.size l*refEstimate cfg l (rows.map Record.edge).toFinset v) := by
  intro a j Y g K unit χ cs box rows rule l active cfg
  let spec:=fun u : Fin a.K=>a.geometry (coords u).1 (coords u).2.1
  let ker:=fun u : Fin a.K=>a.kernel (coords u).1 (coords u).2.1 (coords u).2.2
  let group:=startSlot (priceSlots W τ) j
  let recipe:=a.recipes j
  have ij : coords j=(o,i.succ,p):=by change coords (assigned ..)=_;rw [ProgramRecipe.assigned_eq,coords_slot]
  have idg : group=ProgramRecipe.first o i.succ:=by
    change startSlot (priceSlots W τ) (assigned o i.val I (priceID p))=_
    rw [ProgramRecipe.assigned_eq];exact chronological_groups (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) ..
  have bare := first_coords (W:=W) (τ:=τ) o i.succ
  have geo : spec group=g.physicalGeometry n Y.rate:=by
    unfold spec;rw [idg,bare.1,bare.2];exact t.inner_geometry I n scoreDen o i
  have kernel : ker j=Y.scoreKernel scoreDen:=by
    unfold ker;rw [ij];unfold a TuningInput.program Y; rfl
  have law:=inner_valid t.weight (τ:ℝ) t.time t.grid t.duration t.priceTime t.tolerance t.tolPos
    (t.outerAt I o) (t.innerFactor I o i)
  have valid : DesignValid g ((t.innerFactor I o i+1:ℕ):ℝ) Y.slack:=law.2.2.2.2
  have num : (spec group).size l=g.size n l:=
    geo ▸ g.physical_size n Y.rate l active.le ((by norm_num : (1:ℚ)≤2).trans valid.base) valid.rho valid.exponent
  have inv : (spec group).inverseRate l=dyadicCutoff g.par.exponent (g.level n l):=
    geo ▸ g.physical_inverse n Y.rate l
  have frac : (spec group).fraction l=cfg.candidateRate l:=by unfold Geometry.fraction;rw [inv];rfl
  constructor
  · change (spec group).limit l=_
    unfold Geometry.limit;rw [frac,geo,g.physical_degree];rfl
  · intro v observed
    let digits:=dyadicCutoff g.par.exponent (g.level n l)
    let table:=Vector.ofFn (fun u : Fin (cfg.support+1)=>g.par.polynomial.eval (u.val:ℚ))
    let C:=scoreDen g.par.polynomial K
    let answer:=priceAnswer recipe unit χ cs box rows v
    let proj : ScoreKernel:=⟨cfg.radius,cfg.support,K,C,1,digits,cfg.candidateRate l,cfg.size l,table⟩
    have exact:=integerScore_on_fixed g.par.polynomial K C (scoreDen_valid _ _).2.1 cfg l v rows answer table
      (fun u=>by simp [table]) Nat.one_pos (show 0<digits by change 0<2^_;positivity)
      (show 1≤digits by change 1≤2^_;exact Nat.one_le_two_pow) (by rfl) observed
    change (ScoreKernel.integerScore
      {ker j with
        a:=1
        d:=(spec group).inverseRate l
        candidate:=(spec group).fraction l
        increment:=(spec group).size l} v rows answer)=_
    rw [kernel,inv,frac,num]
    exact exact

end MatchingPTAS.CausalCall
