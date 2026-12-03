import MatchingPTAS.WeightRouterChildResources

/-! The state stored at a stream boundary and the work on the next arrival
can depend on the random choices. Composing the measured transitions retains
only the current state. Work adds over the stream, while peak space is the
maximum over individual arrivals. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength

def meteredRead {n : ℕ} (A : OnePass n) (initial : PMF (MeteredChild A.State))
    (advance : A.State → Record n → PMF (MeteredChild A.State)) (xs : List (Record n)) :=
  xs.foldl (fun p x=>childThen p (fun s=>advance s x)) initial

theorem metered_read_run {n : ℕ} (A : OnePass n) (initial : PMF (MeteredChild A.State))
    (advance : A.State → Record n → PMF (MeteredChild A.State)) (feasible : List (Record n) → Prop)
    (closed : ∀ys e,feasible (ys++[e]) → feasible ys) (S W P W₀ : ℕ)
    (init : initial.map MeteredChild.value=A.start) (initCost : childLimit initial S W₀ (S+P))
    (step : ∀ys e,feasible (ys++[e]) → ∀s∈(A.read A.start ys).support,
      (advance s e).map MeteredChild.value=A.step s e ∧ childLimit (advance s e) S W P)
    (xs : List (Record n)) (valid : feasible xs) :
    (meteredRead A initial advance xs).map MeteredChild.value=A.read A.start xs ∧
      childLimit (meteredRead A initial advance xs) S (W₀+xs.length*W) (S+P) := by
  induction xs using List.reverseRecOn with
  | nil=>simpa [meteredRead,OnePass.read] using And.intro init initCost
  | append_singleton ys e ih=>
    obtain ⟨law,previous⟩:=ih (closed ys e valid)
    let p:=meteredRead A initial advance ys
    have old (a) (ha:a∈p.support) : a.value∈(A.read A.start ys).support := by
      rw [←law]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨a,ha,rfl⟩
    have update : meteredRead A initial advance (ys++[e])=childThen p (fun s=>advance s e) := by
      simp [meteredRead,p,List.foldl_append]
    rw [update]
    constructor
    · rw [child_then_law,show p.map MeteredChild.value=A.read A.start ys from law,A.read_append]
      change (A.read A.start ys).bind _=(A.read A.start ys).bind _
      rw [←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind (A.read A.start ys) (fun s=>A.step s e)]
      apply congrArg (PMF.bindOnSupport _)
      funext s hs
      exact (step ys e valid s hs).1
    · intro z hz
      obtain ⟨a,ha,joint⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨d,hd,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp joint
      obtain ⟨ast,aw,ap⟩:=previous a ha
      obtain ⟨ds,dw,dp⟩:=(step ys e valid a.value (old a ha)).2 d hd
      refine ⟨ds,?_,max_le ap (Nat.add_le_add ast dp)⟩
      change a.work+d.work≤_
      simpa only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using Nat.add_le_add aw dw

end MatchingPTAS.WeightBlocks
