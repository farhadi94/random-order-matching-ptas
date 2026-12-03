import MatchingPTAS.WeightBilledStream
import MatchingPTAS.WeightPreparedBudget

noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank

private def billedGates (b x w : ℕ) :=
  let t:=b*(b+x+1)
  let row:=b+(x+x+b)+(b^b+1)+(t+1)+3
  x*x*(42000*(b+x+1+x+x+1)^6+32*(t+b+1)^2*row+t*(2*w))

private theorem billed_work_bound (b n B h m : ℕ) (hb : 1<b) (fee : Polynomial ℕ)
    (count : m≤n*n) :
    let Λ:=logBudget n h
    let x:=n+B+Λ+1
    m*outerArrival b B n (fee.eval (n+Λ+1))≤billedGates b x (fee.eval x):=by
  intro Λ x
  have nX : n≤x:=by dsimp [x];omega
  have bX : B≤x:=by dsimp [x];omega
  have lx : Λ≤x:=by dsimp [x];omega
  have ix : indexBits n≤x:=by unfold indexBits;dsimp [x,Λ,logBudget];omega
  have small : Nat.log b n≤Nat.log 2 n:=Nat.log_anti_left (by decide) hb
  have lg : Nat.log b n≤x:=by dsimp [x,Λ,logBudget];omega
  have size : routedLimit b n≤b*(b+x+1):=by unfold routedLimit;gcongr
  have index : indexBits (routedLimit b n)≤b*(b+x+1)+1:=
    Nat.add_le_add_right ((Nat.log_le_self 2 _).trans size) _
  have word : rowTransferBits B b n≤b+(x+x+b)+(b^b+1)+(b*(b+x+1)+1)+3:=by
    unfold rowTransferBits slotBits;change indexBits (b*(b+Nat.log b n+1))≤_ at index;gcongr
  have rt:routerScale b B n≤b+x+1+x+x:=by unfold routerScale;gcongr
  have time : fee.eval (n+Λ+1)≤fee.eval x:=polys_mono fee (by dsimp [x];omega)
  apply Nat.mul_le_mul (count.trans (Nat.mul_le_mul nX nX))
  dsimp only [outerArrival,billedGates];gcongr

theorem budget_power (P : Polynomial ℕ) : ∃C e : ℕ,∀x,0<x → P.eval x≤C*x^e:=by
  let d:=P.support.sup id
  refine ⟨∑i∈P.support,P.coeff i,d,?_⟩
  intro x hx
  rw [Polynomial.eval_eq_sum,Polynomial.sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Finset.le_sup (f:=id) hi))

theorem outer_budget_bounds {b : ℕ} (hb : 1<b) (store fee : Polynomial ℕ) :
    ∃space time : Polynomial ℕ,∀n h B m,0<n → m≤n*n →
    let Λ:=logBudget n h
    let S:=n*store.eval Λ
    outerResident b B n S+outerPeak b B n S S≤n*(B+Λ)*space.eval Λ ∧
    m*outerArrival b B n (fee.eval (n+Λ+1))≤time.eval (n+B+Λ+1):=by
  let U:=512*(b+1)^3+4*(b+1)*(b^b+1)
  let C:=8*(b+1)^2+4*U+2
  let space:Polynomial ℕ:=Polynomial.C C*Polynomial.X*(store+1)
  have fp : PolyCost (fun x=>fee.eval x):=⟨fee,fun _=>le_rfl⟩
  obtain ⟨time,work⟩ : PolyCost (fun x=>billedGates b x (fee.eval x)):=by
    dsimp only [billedGates];polycost
  refine ⟨space,time,?_⟩
  intro n h B m hn count Λ S
  have peak:=outer_public_space hb n h B (store.eval Λ) S S hn le_rfl le_rfl
  refine ⟨peak.trans_eq ?_,(billed_work_bound b n B h m hb fee count).trans (work _)⟩
  simp [space,C,U];ring

/-- Every prefix of the original rational-weight stream has the same
state law as the ordered router. The bounds concern that same execution.
The two polynomials are fixed before the input, precision, and length. -/
theorem billed_stream_budget {b : ℕ} (hb : 1<b) (store fee : Polynomial ℕ) :
    ∃space time : Polynomial ℕ,∀n h B,0<n →
    let Λ:=logBudget n h
    let x:=n+B+Λ+1
    let S:=n*store.eval Λ
    ∀(G : GraphInput n), (∀r∈G.records,recordBound B r) →
    ∀(A : Labeled n) (r : ChildReader A),RoutedChild (b:=b) A r.resident r.start r.step S (fee.eval (n+Λ+1)) S →
    ∀(xs : List (Record n)), (∀y∈xs,y∈G.records) → xs.length≤n*n →
      let M:=orderedMachine hb A r.resident r.start r.step
      let fixed:=routeStorage b B n
      let init:=PMF.pure (⟨emptyDirectory b A.core.State,fixed,0,fixed⟩ : MeteredChild _)
      let run:=meteredRead M init (billedDispatch hb A B S r.resident r.start r.step) xs
      run.map MeteredChild.value=M.read M.start xs ∧
      childLimit run (n*(B+Λ)*space.eval Λ) (time.eval x) (n*(B+Λ)*space.eval Λ):=by
  obtain ⟨space,time,budget⟩:=outer_budget_bounds hb store fee
  refine ⟨space,time,?_⟩
  intro n h B hn Λ x S G bounded A r child xs src len M fixed init exec
  obtain ⟨law,bill⟩:=paid_outer_stream hb hn G B bounded A r.resident r.start r.step S (fee.eval (n+Λ+1)) S child xs src len
  obtain ⟨pk,gates⟩:=budget n h B xs.length hn len
  exact ⟨law,fun s hs=>let old:=bill s hs
    ⟨old.1.trans ((Nat.le_add_right ..).trans pk),old.2.1.trans gates,old.2.2.trans pk⟩⟩

end MatchingPTAS.WeightBlocks
