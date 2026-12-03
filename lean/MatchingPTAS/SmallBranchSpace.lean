import MatchingPTAS.SmallRankController
import MatchingPTAS.PrefixBankEncoding

/-! Space for the small-rank fallback and for the bounded copy selected
from its public horizon. -/
namespace MatchingPTAS.WeightBlocks
open Resources UnknownLength
variable {n : ℕ}

def InputStates (A : OnePass n) (B m : ℕ) := BranchReach (fun _ : Fin 1 => A) B m 0

private def widen {α : Type} (e : α ↪ Fin (2^u)) (le : u≤v) : α ↪ Fin (2^v) :=
  e.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) le))

theorem buffered_space (ids : n≤2^v) (size : m<2^q) (B cap L W : ℕ) :
    Nonempty (InputStates (bufferedBranch n cap L W).core B m ↪ Fin (2^(q+(1+((v+v)+(B+B)+1)*cap)))) := by
  let empty := labeledArchive (n:=n) (k:=0) (cap:=0) (fun _ _ _ => false) (fun _ => 1) 0 0
  let codes (i : Fin 1) : BranchReach (fun _ : Fin 1 => empty.core) B m i ↪ Fin (2^0) :=
    ⟨fun _ => 0,fun x y _ => Subtype.ext (funext fun j : Fin 0 => Fin.elim0 j)⟩
  obtain ⟨packed⟩ := prefix_bank_encoding (N:=fun _ : Fin 1 => 0) (cap:=cap) ids size codes
  exact ⟨packed⟩

theorem by_horizon_space (ids : n≤2^v) (size : m<2^q) (B threshold L W N w : ℕ) (big : ℕ→Labeled n)
    (physical : ∀j,j≤n*n → Nonempty (InputStates (big j).core B m ↪ Fin (2^w))) :
    Nonempty (InputStates (byHorizon n threshold L W big N).core B m ↪
      Fin (2^(max (q+(1+((v+v)+(B+B)+1)*(2*n*threshold))) w))) := by
  unfold byHorizon
  split
  · obtain ⟨e⟩ := buffered_space ids size B (2*n*threshold) L W
    exact ⟨widen e (le_max_left _ _)⟩
  · obtain ⟨e⟩ := physical (min N (n*n)) (min_le_right _ _)
    exact ⟨widen e (le_max_right _ _)⟩

end MatchingPTAS.WeightBlocks
