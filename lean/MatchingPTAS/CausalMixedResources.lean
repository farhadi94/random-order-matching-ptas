import MatchingPTAS.ResourceConcrete
import MatchingPTAS.CausalCommandPlan

/-! The implemented mark-only outer commands fit the resource budget with
their actual quota distribution and exactly the output that it produces. -/
namespace MatchingPTAS.Resources
variable {n k cap b B : ℕ}

theorem mixed_resources (xs : List (Record n)) (guardWidth : ℕ) (I D : ℕ)
    (code : CopyCode n k cap b) (g : Fin k→Geometry) (kern : Fin k→ScoreKernel)
    (recipes : Fin k→TestRecipe k b) (units : Record n→ℕ) (A C H Λ s M h : ℕ)
    (data : GeometryData g s M) (stages : ∀j,(g j).stages≤H*Λ)
    (hn : 0<n) (pΛ : 0<Λ) (ids : n≤2^Λ) (edges : xs.length<n^2+1)
    (limit : cap≤A*n*Λ^C) (numerical : guardWidth≤A*Λ^2)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) (b*n))
    (colorsFit : colors.widthBound (geometricWord s M H Λ)) (event : Finset (Edge n)→Bool) :
    let m:=retryExponent k A H C b Λ
    let root:=priceCallback (n:=n) (cap:=cap) recipes units
    let ss:=CausalCommandPlan.program I D (fun j=>(g j).stages) (fun j=>(g j).initial) (fun j=>(g j).inverseRate)
    let actual:=knownCopy (configuredCode code g kern root) colors.law (frameGuard guardWidth) (drawPlan xs.length ss)
    let Reach:={u : actual.State // ∃ys : List (Record n), (∀r∈ys,recordBound B r) ∧ u∈(actual.read actual.start ys).support}
    let tree:=physicalTree (configuredCode code g kern root) (frameGuard guardWidth) colors ss xs
    let T:=treeBudget xs.length ss.length k cap (b*n)
    let J:=k*(4*H+2)+3
    (∃bits : ℕ, bits≤(40*(k+b+1)*(A+1)+3*(J+1)^2)*n*Λ^(C+2+2)*(B+Λ) ∧ Nonempty (Reach ↪ Fin (2^bits))) ∧
    tree.worstBits (m+h)≤T*((m+h)*geometricWord s M H Λ) ∧
      ((((actual.read actual.start xs).bind actual.finish).map event) true).toReal-(1/2:ℝ)^h ≤
        tree.cappedMean (m+h) (fun a=>if event a then 1 else 0) := by
  intro m root ss actual Reach tree T J
  let groups:=List.finRange k
  let P:=k*(4*H+2)
  have sub : ss.Sublist (programRows g groups):=CausalCommandPlan.program_sublist ..
  have size:=scheduled_bound groups (fun j=>(g j).stages) (fun j=>(g j).initial) (fun j=>(g j).inverseRate)
    (H*Λ) (fun j _=>stages j)
  have len : ss.length≤P*Λ := by
    have sz : (programRows g groups).length≤k*(4*(H*Λ)+2) := by
      simpa only [programRows,groups,List.length_finRange] using size
    have p : 4*(H*Λ)+2≤(4*H+2)*Λ := by nlinarith
    exact (sub.length_le.trans sz).trans ((Nat.mul_le_mul_left k p).trans_eq (by dsimp [P];ring))
  have req : T≤2^m := request_logarithm xs.length ss.length n k cap (b*n) A P C b Λ pΛ ids
    (by omega) len limit le_rfl
  have bound:=program_rates code g kern root groups s M H Λ data pΛ stages
  have quota : requestsFit ss (geometricWord s M H Λ):=fun j p hp=>bound.2 j p (sub.subset hp)
  refine ⟨?_,full_bit_budget _ _ colors ss xs bound.1 quota colorsFit event m h req⟩
  let q:=J*Λ
  have plan : ss.length≤q := len.trans (Nat.mul_le_mul_right Λ (by dsimp [P,J];omega))
  have quotaWidth : xs.length<2^q := by
    have ed:=Nat.pow_le_pow_left ids 2
    have exp : 2*Λ+1≤q := (show 2*Λ+1≤3*Λ by omega).trans (Nat.mul_le_mul_right Λ (by dsimp [J];omega))
    have grow:=Nat.pow_le_pow_right (by decide : 0<2) exp
    rw [pow_succ,Nat.mul_comm 2 Λ,pow_mul] at grow
    have pos : 0<(2^Λ)^2 := by positivity
    nlinarith
  exact known_copy_resource ss xs.length _ colors.law Λ A C 2 J Λ ids
    (plan.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=q)))) quotaWidth hn pΛ le_rfl limit numerical plan le_rfl

end MatchingPTAS.Resources
