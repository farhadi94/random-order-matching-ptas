import MatchingPTAS.AllWeightsFromLarge
import MatchingPTAS.SmallBranchSpace
import MatchingPTAS.WeightWrapperSpace

/-! The actual arbitrary-weight machine with a small-rank fallback, all
horizon branches, and all live blocks fits a common finite set of states. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources UnknownLength
variable {n b m v q : ℕ}

theorem wrapped_capacity (hb : 20≤b) (hn : 0<n) (ids : n≤2^v) (input : m<2^q)
    (B threshold shortRadius endRadius h w : ℕ) (big : ℕ→Labeled n)
    (physical : ∀j,j≤n*n → Nonempty (InputStates (big j).core (b^b) m ↪ Fin (2^w))) :
    let W := b^b
    let f := 1+(1/(b:ℝ))/(W:ℝ)
    let reserve := 2*n*(W*b*level b n h)
    let d := bankSize n f
    let copy := max (q+(1+((v+v)+(W+W)+1)*(2*n*threshold))) w
    let inner := q+(1+((v+v)+(W+W)+1)*reserve)+copy*d
    let M := wrapped hb n threshold shortRadius endRadius h big
    Nonempty (InputStates M B m ↪ Fin (2^((1+((B+1)+(B+1)))+
      (((b+(B+B+b))+inner)+1)*(b*(b+Nat.log b n+1))))) := by
  intro W f reserve d copy inner M
  let N := fun i : Fin d => LengthGrid.lengthAt f i.val
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have wp : 0<(W:ℝ) := by dsimp [W];positivity
  have hf : 1<f := lt_add_of_pos_right _ (div_pos (by positivity) wp)
  let A := fun i : Fin d => byHorizon n threshold shortRadius W big (N i)
  let P := polyBank A N (selectedIndex n f hf) reserve endRadius W
  let enc (i : Fin d) : BranchReach (fun j => (A j).core) W m i ↪ Fin (2^copy) :=
    (by_horizon_space ids input W threshold shortRadius W (N i) w big physical).some
  exact weighted_prefix_encoding A N (selectedIndex n f hf) reserve endRadius W B m v q copy hn
    (by omega) ids input enc

end MatchingPTAS.WeightBlocks
