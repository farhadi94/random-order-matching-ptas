import MatchingPTAS.ResourceSerialPhysicalScore
import MatchingPTAS.ResourceSerialScannedLayout
namespace MatchingPTAS.Resources.Serial
open Finset CausalCall LocalPatterns QFormula

/-- All polynomial literal words of the priced tuple are a finite
accuracy-dependent ROM. The changing number of vertices and stage only
affect the separately addressed rate and scale words. -/
theorem fixed_degree_literals {W} {τ:ℚ} (t:TuningInput W τ) (I n l:ℕ)
    (j:Fin (t.program I n scoreDen).K) (i k:ℕ) :
    let g:=installedKernel (t.program I n scoreDen) j i
    let base:=installedKernel (t.program I 0 scoreDen) j 0
    let width:=(l+1)*tableSize g.support+1
    fractionBits width (rootPolynomial g k).num (rootPolynomial g k).den=
      fractionBits ((l+1)*tableSize base.support+1) (rootPolynomial base k).num (rootPolynomial base k).den:=by rfl

set_option maxRecDepth 12000 in
theorem template_cost_poly (D l:ℕ): PolyCost (fun v=>templatePositionCost D v l):=by
  simp only [templatePositionCost,templateCost,rawBuildCost,partCost,fieldCost,maskCost];polycost

theorem template_cost_mono (D l:ℕ) {v x:ℕ} (leq:v≤x) :
    templatePositionCost D v l≤templatePositionCost D x l:=by
  simp only [templatePositionCost,templateCost,rawBuildCost,partCost,fieldCost,maskCost];gcongr

theorem template_budget {k} (D:Fin k→ℕ) (l:ℕ) :
   ∃P:Polynomial ℕ,∀cap v x,cap≤x→v≤x→
    (univ.sup (fun j=>(D j+1)*((cap+1)^D j*templatePositionCost (D j) v l)))≤P.eval x:=by
  let f:=fun (j:Fin k) (x:ℕ)=>(D j+1)*((x+1)^D j*templatePositionCost (D j) x l)
  obtain ⟨P,poly⟩:=PolyCost.finite univ f (fun j _=>by
    have term:=template_cost_poly (D j) l
    change PolyCost (fun x=>(D j+1)*((x+1)^D j*templatePositionCost (D j) x l));polycost)
  refine ⟨P,?_⟩;intro cap v x small keys;apply le_trans _ (poly x)
  apply Finset.sup_le;intro j _
  have mono:templatePositionCost (D j) v l≤templatePositionCost (D j) x l:=template_cost_mono _ _ keys
  have term:(D j+1)*((cap+1)^D j*templatePositionCost (D j) v l)≤f j x:=by unfold f;gcongr
  exact term.trans (single_le_sum (f:=fun j=>f j x) (fun _ _=>Nat.zero_le _) (mem_univ j))

theorem tuned_template_room {W} {τ:ℚ} (t:TuningInput W τ) (I l:ℕ) :
    ∃P:Polynomial ℕ,∀n v,0<n→∀j i,
      templatePositionCost (installedKernel (t.program I n scoreDen) j i).support v l≤n*P.eval v:=by
  let a:=t.program I 0 scoreDen;let D:=fun j:Fin a.K=>(installedKernel a j 0).support
  obtain ⟨P,gate⟩:=PolyCost.finite (univ : Finset (Fin a.K)) (fun j v=>templatePositionCost (D j) v l)
    (fun j _=>template_cost_poly (D j) l)
  refine ⟨P,?_⟩;intro n v hn j i
  have bound:templatePositionCost (D j) v l≤∑j:Fin a.K,templatePositionCost (D j) v l:=
    single_le_sum (f:=fun j=>templatePositionCost (D j) v l) (fun _ _=>Nat.zero_le _) (mem_univ j)
  exact bound.trans ((gate v).trans (Nat.le_mul_of_pos_left _ hn))
end MatchingPTAS.Resources.Serial
