import MatchingPTAS.WeightRouterEOFJoint
import MatchingPTAS.WeightOuterPolynomial

/-! For a fixed approximation, the search radius is fixed. Neither the
precision of an original rational nor the number of retained labels
occurs in the exponent of the running time. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial ReportArrays

def originalScoreWork (b B n v w rows : ℕ) :=
  let U:=1+n*(w+1)
  let lookup:=rows*(6*v+1+0+(20*w+6)*(w+w)+1+8*w)
  let score:=n*(lookup+(15*w+5)*U)
  rows*(10*(B+2))+(b+1)*(2*score+(20*U+6)*(U+U))

theorem public_terminal_time (b L : ℕ) :
    ∃p : Polynomial ℕ,∀n B v radius m rows w x : ℕ,
      n≤x → B≤x → v≤x → m≤x → rows≤x → w≤x → radius≤L →
      b*(b+Nat.log b n+1)*recoverLimit n v (b^b) radius m+
        outerWorkLimit b B n v+originalScoreWork b B n v w rows≤p.eval x := by
  let W:=b^b
  let other:=fun x : ℕ=>b*(b+x+1)*recoverLimit x x W L x+
    (b*(b+x+1)*x)*offerGates b (indexBits W) (x+b)+originalScoreWork b x x x x x
  have poly : PolyCost other:=by
    dsimp only [other,recoverLimit,probeGates,maskGates,offerGates,originalScoreWork];polycost
  obtain ⟨p,bound⟩:=poly
  obtain ⟨q,outer⟩:=public_outer_time b
  refine ⟨p+q,?_⟩
  intro n B v r m rows w x nx bx vx mx rx wx rad
  have a:=outer n B v x nx bx vx
  have l : Nat.log b n≤x:=(Nat.log_le_self ..).trans nx
  have R : recoverLimit n v W r m≤recoverLimit x x W L x:=by
    apply (recovery_mono n v W rad mx).trans
    dsimp only [recoverLimit,probeGates,maskGates];gcongr
  have score : originalScoreWork b B n v w rows≤originalScoreWork b x x x x x:=by dsimp only [originalScoreWork];gcongr
  have scan : (b*(b+Nat.log b n+1)*n)*offerGates b (indexBits W) (B+b)≤
      (b*(b+x+1)*x)*offerGates b (indexBits W) (x+b):=by dsimp only [offerGates];gcongr
  have child : b*(b+Nat.log b n+1)*recoverLimit n v W r m≤b*(b+x+1)*recoverLimit x x W L x:=by gcongr
  have outerOnly : terminalGates b B n v+trafficBound b n*transferWidth b B n v≤q.eval x:=
    (Nat.le_add_left _ _).trans a
  rw [Polynomial.eval_add]
  apply le_trans (b:=other x+q.eval x) _ (Nat.add_le_add_right (bound x) _)
  dsimp only [other,outerWorkLimit]
  change b*(b+Nat.log b n+1)*recoverLimit n v W r m+_+_≤_
  dsimp only [W] at scan child
  dsimp only [W]
  omega

end MatchingPTAS.WeightBlocks
