import MatchingPTAS.CausalFairPrefixBudget
import MatchingPTAS.CausalAllWeightsSpace
import MatchingPTAS.ResourceSerialScheduleStage

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset
variable {W : ℕ} {τ : ℚ}

theorem setup_menu (t : TuningInput W τ) (I : ℕ) :
    ∃J L : ℕ,∀n h,let a:=t.program I n scoreDen
    let Λ:=logBudget n h;let q:=(J+3)*Λ
    let cap:=t.capacity I n
    0<q ∧ n^2<2^q ∧ a.schedule.length≤J*Λ ∧ a.schedule.length≤2^q ∧
    0<L*Λ^2 ∧ Bounds (a.code (n:=n) (cap:=cap) inputUnits) (L*Λ^2) ∧ requestsFit a.schedule (L*Λ^2):=by
  obtain ⟨s,M,H,geom⟩:=t.geometry_constants I scoreDen
  let J:=(t.program I 0 scoreDen).K*(4*H+2)
  refine ⟨J,geometricWord s M H 1,?_⟩
  intro n h a Λ q cap
  obtain ⟨⟨data⟩,stages⟩:=geom n h
  have pos : 0<Λ:=Nat.succ_pos _
  let code:=configured (priceSlots W τ) (a.baseCode (n:=n) (cap:=cap) inputUnits) a.edgeTest
  let kern:=fun (j : Fin a.K)=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2
  have fits:=program_rates code a.spec kern (priceCallback a.recipes inputUnits) (List.finRange a.K) s M H Λ data pos stages
  have sub:=CausalCommandPlan.program_sublist I (priceSlots W τ) (fun j=>(a.spec j).stages)
    (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)
  have sch:=scheduled_bound (List.finRange a.K) (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial)
    (fun j=>(a.spec j).inverseRate) (H*Λ) (fun j _=>stages j)
  simp only [List.length_finRange] at sch
  have win : a.schedule.length≤J*Λ:=by
    have bound:=sub.length_le.trans sch
    exact bound.trans ((Nat.mul_le_mul_left a.K (show 4*(H*Λ)+2≤(4*H+2)*Λ by nlinarith only [pos])).trans_eq (by dsimp [J];ring))
  have logs : Nat.log 2 (n^2)+1≤2*Λ := (square_log n).trans
    (Nat.mul_le_mul_left 2 (by dsimp [Λ,logBudget];omega))
  have qlow : 2*Λ≤q:=by dsimp [q];nlinarith
  have len : a.schedule.length≤q:=by apply win.trans;dsimp [q];gcongr;omega
  have word : geometricWord s M H Λ=geometricWord s M H 1*Λ^2:=by simp [geometricWord]
  refine ⟨by omega,(Nat.lt_pow_succ_log_self (by decide : 1<2) (n^2)).trans_le
    (Nat.pow_le_pow_right (by decide) (logs.trans qlow)),win,len.trans q.lt_two_pow_self.le,?_,?_,?_⟩
  · rw [←word];unfold geometricWord;positivity
  · rw [←word];exact fits.1
  · rw [←word];intro j p h;exact fits.2 j p (sub.subset h)

end MatchingPTAS.Resources.Serial
