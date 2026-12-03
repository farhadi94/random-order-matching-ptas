import MatchingPTAS.CausalCallVotes
import MatchingPTAS.CausalCallCoordinates

/-! Appending later trained groups gives the same joint law on every
previous suffix vote for a fixed original label. New ticket fields are
independent coordinates and may be drawn after exposing the old ones. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Concentration
variable {n k : ℕ}

def prefixIndex (c : ℕ) (bound : c≤k) : Fin c ↪ Fin k :=
  ⟨fun i=>i.castLE bound,fun _ _ h=>Fin.ext (congrArg (fun v : Fin k=>v.val) h)⟩

theorem prefix_marginal (permit : Fin k→ Vector Bool k→ Record n→ Bool) (causal : readsEarlier permit)
    (rates : Fin k→ ℕ→ ℚ) (old new : Vector (Option (Departure n)) k) (c : ℕ) (bound : c≤k)
    (same : ∀j : Fin k,j.val<c→ old[j.val]=new[j.val]) (x : Record n)
    (observe : Vector Bool k→ ℝ) (uses : ∀u v,bitAgree c u v→ observe u=observe v) :
    productMean (ticketLaw rates old x) (fun t=>observe (voteBits permit old x t)) =
    productMean (ticketLaw rates new x) (fun t=>observe (voteBits permit new x t)) := by
  let ids:=prefixIndex c bound
  let keep (t : Fin c→ Bool) := pad ids t false
  have restrict (v : Vector (Option (Departure n)) k)
      (eq : ∀j : Fin k,j.val<c→ v[j.val]=old[j.val]) (t : Fin k→ Bool) :
      observe (voteBits permit v x t)=observe (voteBits permit old x (keep (fun i=>t (ids i)))) := by
    apply uses
    apply persistent_votes permit causal _ _ _ eq
    intro j hj
    let i : Fin c := ⟨j.val,hj⟩
    have h : ids i=j := Fin.ext rfl
    rw [←h]
    exact (pad_read ids (fun j=>t (ids j)) false i).symm
  let query (t : Fin c→ Bool):=observe (voteBits permit old x (keep t))
  have project (v : Vector (Option (Departure n)) k) (eq : ∀j : Fin k,j.val<c→ v[j.val]=old[j.val]) :
      productMean (ticketLaw rates v x) (fun t=>observe (voteBits permit v x t)) =
      productMean (fun i=>ticketLaw rates v x (ids i)) query := by
    rw [←coordinate_projection (ticketLaw rates v x) ids query]
    congr 1;funext t;exact restrict v eq t
  rw [project old (fun _ _=>rfl),project new (fun j hj=>(same j hj).symm)]
  congr 1;funext i
  unfold ticketLaw
  rw [same (ids i) i.isLt]

end MatchingPTAS.CausalCall
