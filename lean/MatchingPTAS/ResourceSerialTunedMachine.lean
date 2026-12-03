import MatchingPTAS.ResourceSerialAllMenu
import MatchingPTAS.ResourceSerialMachineModel
import MatchingPTAS.ResourceSerialConfiguredScale
import MatchingPTAS.CausalFairLimitWord

noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

/-- Widths and stage-rates for every true reference, without input-dependent
threshold advice. -/
theorem recipe_rates {W} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) :
    ∃C R : ℕ,∀n h,let a:=t.program I n scoreDen;let Λ:=logBudget n h;let cap:=t.capacity I n
    (∀j,(a.toll j).num.natAbs<2^C ∧ (a.toll j).den<2^C) ∧ Bounds (a.code (n:=n) (cap:=cap) inputUnits) (R*Λ^2) := by
  obtain ⟨s,M,H,geometry⟩:=t.geometry_constants I scoreDen
  let base:=t.program I 0 scoreDen
  let toll:=fun j : Fin base.K=>(base.toll j).num.natAbs+(base.toll j).den
  let C:=univ.sup toll
  refine ⟨C,geometricWord s M H 1,?_⟩
  intro n h a Λ cap
  obtain ⟨⟨data⟩,stages⟩:=geometry n h
  let code:=configured (priceSlots W τ) (a.baseCode (n:=n) (cap:=cap) inputUnits) a.edgeTest
  let kern:=fun j : Fin a.K=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2
  have ro:=program_rates code a.spec kern (priceCallback a.recipes inputUnits) (List.finRange a.K) s M H Λ data (Nat.succ_pos _) stages
  constructor
  · intro j
    have lim:toll j<2^C:=(le_sup (f:=toll) (mem_univ j)).trans_lt Nat.lt_two_pow_self
    change (base.toll j).num.natAbs<2^C ∧ (base.toll j).den<2^C
    dsimp only [toll] at lim;omega
  · have word : geometricWord s M H Λ=geometricWord s M H 1*Λ^2:=by simp [geometricWord]
    rw [←word];exact ro.1

/-- Complete instantiation of the physical register writer. The same
denominator drives each estimate, endpoint accumulator and close-stage
comparison. Only the input precision B and the public n,confidence vary. -/
theorem tuned_machine {W} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) :
    ∃T Q L C R Z Y : ℕ,∃P : Polynomial ℕ,∀n h B guard,0<n→
      let Λ:=logBudget n h
      let a:=t.program I n scoreDen
      let cap:=t.capacity I n
      let out:=Q*Λ^2+2+L*Λ
      let count:=wordBits (a.K*cap+cap+1)
      let clock:=wordBits (T*Λ+3)
      let z:=Z+Λ+1
      let w:=Y*(Λ+1)
      ∃m : RegisterMachine a n cap out Λ,∃A fee,
        (∀G : GraphInput n,WeightBlocks.IntegerInput G W→m.Model (GoodLabel G B) A fee) ∧
        m.B=B ∧ m.C=C ∧ m.S=T*Λ ∧ m.units=inputUnits ∧ m.rateWidth=R*Λ^2 ∧
        m.countWidth=count ∧ m.clockWidth=clock ∧ m.guardWidth=guard ∧
        val m.one=(gridFactors a.spec (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2) (a.code (n:=n) (cap:=cap) inputUnits).group).prod ∧
        (∀j,(a.spec j).stages≤T*Λ) ∧ val m.one≤A ∧ A<2^(Q*Λ^2) ∧ n^2*A<2^(Q*Λ^2) ∧ m.S<2^(Q*Λ^2) ∧ n^2*A+A<2^out ∧
        (∀s∈a.schedule,Permitted (a.code (n:=n) (cap:=cap) inputUnits) (val m.one) A (T*Λ) s.1) ∧
        fee≤P.eval (n+cap+Λ+B+z+w+out) := by
  obtain ⟨cl,u,Z,Y,pol,menu⟩:=configured_polynomial t I
  obtain ⟨C,R,rates⟩:=recipe_rates t I
  obtain ⟨T,Q,grid⟩:=t.fair_stage_parameters I
  obtain ⟨L,cuts⟩:=t.limit_words I
  obtain ⟨q,scales⟩:=configured_scales t I
  let base:=t.program I 0 scoreDen
  let D:=Finset.univ.sup (fun j : Fin base.K=>(installedKernel base j 0).support)
  let X:Polynomial ℕ:=Polynomial.X
  let K:ℕ→Polynomial ℕ:=Polynomial.C
  let scoreExtra:=K q*X*(10*(X+K D+2+K q*X))+X*(10*(X+K D+2+K q*X+X))+
    (X+K D+2+K q*X+X)*(6*(K q*X+1))
  refine ⟨T,Q,L,C,R,Z,Y,pol+scoreExtra,?_⟩
  intro n h B guard hn Λ a cap out count clock z w
  let D0:=(gridFactors a.spec (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2) (a.code (n:=n) (cap:=cap) inputUnits).group).prod
  obtain ⟨A,stages,pos,unitRoom,df,af,total,stageFit,permitted,_⟩:=grid n h hn (inputUnits (n:=n))
  change 0<D0 at pos;change D0≤A at unitRoom;change D0<2^(Q*Λ^2) at df
  change A<2^(Q*Λ^2) at af;change n^2*A<2^(Q*Λ^2) at total
  have pΛ:0<Λ:=Nat.succ_pos _
  have ids:n≤2^Λ:=Nat.le_of_lt <| (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [Λ,logBudget];omega))
  have widen:2^(Q*Λ^2)≤2^out:=Nat.pow_le_pow_right (by decide) (by dsimp[out];omega)
  let one:=fromNat out D0
  have valOne:val one=D0:=fromNat_val _ _ (df.trans_le widen)
  have plus: n^2*A+A<2^out:=by
    have dup:n^2*A+A<2^(Q*Λ^2+1):=by rw [show 2^(Q*Λ^2+1)=2^(Q*Λ^2)*2 from pow_succ ..];omega
    exact dup.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [out];omega))
  obtain ⟨cut,allCuts⟩:=cuts n h D0 (Q*Λ^2+2) hn pos (df.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) inputUnits
  obtain ⟨s,M,data,allScales⟩:=scales n h
  let scale:=configuredScale a data (q*Λ)
  have fits: a.K*cap+cap+1≤2^count:=(wordBounds _ (by omega)).1
  have clockFits:T*Λ+3≤2^clock:=(wordBounds _ (by omega)).1
  have short:a.K*cap<2^count:=by omega
  have room:cap<2^count:=by omega
  obtain ⟨param⟩:=menu n B h hn
  let m:=installedMachine a ids B C (T*Λ) (R*Λ^2) count clock guard u z w cl one short room scale cut
  let x:=n+cap+Λ+B+z+w+out
  let extra:=Finset.univ.sup (fun k : Fin a.K=>gridCost (installedKernel a k 0).support w (q*Λ) out)
  let fee:=pol.eval (n+cap+Λ+B+z+w)+extra
  have baseModel (G : GraphInput n) (ints : WeightBlocks.IntegerInput G W):=installed_machine a ids B C (T*Λ) (R*Λ^2) count clock guard u z w cl _ param one short room scale cut A
    (valOne ▸ pos) (valOne ▸ unitRoom) (af.trans_le widen) (by omega) (rates n h).1 (rates n h).2 allScales
    (fun j i=>valOne ▸ allCuts j i) G ints
  refine ⟨m,A,fee,baseModel,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,valOne,stages,valOne ▸ unitRoom,af,total,stageFit,plus,?_,?_⟩
  · intro row member;change Permitted _ (val one) _ _ _;rw [valOne];exact permitted row member
  · have mono : pol.eval (n+cap+Λ+B+z+w)≤pol.eval x:=by
      simp only [Polynomial.eval_eq_sum,Polynomial.sum];apply Finset.sum_le_sum;intro j _
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [x];omega) _)
    have le : extra≤scoreExtra.eval x:=by
      apply Finset.sup_le;intro j _
      have d : (installedKernel a j 0).support≤D:=Finset.le_sup (f:=fun j : Fin base.K=>(installedKernel base j 0).support) (mem_univ j)
      have hw:w≤x:=by dsimp [x];omega
      have hq:q*Λ≤q*x:=Nat.mul_le_mul_left q (by dsimp [x];omega)
      have ho:out≤x:=by dsimp [x];omega
      simp only [scoreExtra,X,K,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_one]
      unfold gridCost;gcongr
    rw [Polynomial.eval_add];exact Nat.add_le_add mono le

end MatchingPTAS.Resources.Serial
