import MatchingPTAS.ResourceSerialStartupCost
import MatchingPTAS.ResourceSerialAddressedScore

namespace MatchingPTAS.Resources.Serial
open CausalCall

/-- The integer clock multiplier used by every addressed root can occupy
the raw-increment workspace after the vote ROM is filled. The actual
scale compiler already computed its bits; exposing this wire has
zero extra arithmetic gates. -/
noncomputable def scaleWithRate {s M} {O I W} {τ:ℚ} (a:ProgramRecipe O I W τ) (H Λ c d:ℕ)
    (data:GeometryData a.spec s M) (j:Fin a.K) (i:ℕ) :=
  let slot:=startSlot (priceSlots W τ) j
  let q:=(2*(s+s*(H+1)*M+1)+c+1)*Λ
  let g:=stageFields a.spec H Λ data slot i
  let job:=packScale q (data.numerator slot) g.result.1.1 g.result.1.2 g.result.2 (installedKernel a j i).common
  WithGates.mk (job.result,resizeWord d g.result.2) (g.gates+job.gates)

theorem scale_rate_tap {s M} {O I W} {τ:ℚ} (a:ProgramRecipe O I W τ) (T H Λ c:ℕ)
    (data:GeometryData a.spec s M) (positive:0<Λ)
    (st:∀j,(a.spec j).stages≤T*Λ) (sh:∀j,(a.spec j).stages≤H*Λ) (j:Fin a.K) (i:ℕ) :
    let d:=(2*(s+s*(T+1)*M+1)+1)*Λ
    let job:=scaleWithRate a H Λ c d data j i
    job.gates=(cacheScale a H Λ c data j i).gates ∧ job.result.1=(cacheScale a H Λ c data j i).result ∧
    ∀w,resizeWord w job.result.2=fromNat w (installedKernel a j i).d:=by
  intro d job
  let slot:=startSlot (priceSlots W τ) j
  let g:=stageFields a.spec H Λ data slot i
  have val_ : val g.result.2=(a.spec slot).inverseRate i:=
    (scheduled_stage a.spec s M H Λ data sh positive slot i).2.2.1
  have fit:(a.spec slot).inverseRate i<2^d:=by
    refine (rate_exponent a.spec s M T Λ positive data st slot i).2.trans_lt ?_
    apply Nat.pow_lt_pow_right (by decide)
    unfold d;apply Nat.mul_lt_mul_of_pos_right _ positive
    omega
  have id:val (resizeWord d g.result.2)=(a.spec slot).inverseRate i:=
    (resize_word _ _ (val_ ▸ fit)).trans val_
  refine ⟨rfl,rfl,?_⟩;intro w
  change resizeWord w (resizeWord d g.result.2)=_
  rw [rewire,id];rfl

end MatchingPTAS.Resources.Serial
