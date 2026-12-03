import MatchingPTAS.SamplingAcquisition

/-! # Acquiring physical edges under the joint reference, training and hash law

The initial reference coins may have arbitrary real bias. Each later training
window uses its actual finite digit distribution. The last, independent hash
is evaluated on the original suffix edge list.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Sampling Concentration Real
open scoped NNReal Classical
variable {n m k u : ℕ}

def suffixFailure (cfg : Config n) (N : ℕ) (d : Input n) (F : Finset (Fin n))
    (hard small : ℕ) (target : ℚ) :=
  ((mean (arrivalBias cfg N d.training) (fun z =>
    if optimumWeight (internalEdges (returned hard d z) F) (fun _ => 1) ≤ target ∨
      small≤(rawSelected d z).card ∨ small≤(returned hard d z).card then 1 else 0):ℚ):ℝ)

structure HashCertificate (cfg : Config n) (N : ℕ) (d : Input n) (F : Finset (Fin n))
    (k : ℕ) (deviation target : ℚ) (intensity : ℝ) where
  R : ℕ → Finset (Edge n)
  a : RankBudget n
  s : SpaceBudget n
  owner : Edge n → Fin k
  cover : Fin k → Fin n
  scope : F=a.F
  unseen : ∀ i≤N, d.suffix.toFinset ⊆ R i
  rank : GoodRank cfg N d R a
  space : GoodSpace cfg N d R a s
  covered : ∀ e∈d.suffix.toFinset,e.Incident (cover (owner e))
  accurate : target≤rankCutoff cfg N d a deviation
  size : intensityBudget N a s≤ intensity

theorem suffix_bernoulli_bound (cfg : Config n) (N : ℕ) (d : Input n) (F : Finset (Fin n))
    (hard small : ℕ) (fit : small≤hard) (target deviation : ℚ) (positive : 0≤deviation)
    (intensity : ℝ) (hk : 0<k) (rate : ∀ i,0≤cfg.size i) :
    suffixFailure cfg N d F hard small target ≤ 1 ∧
    (HashCertificate cfg N d F k deviation target intensity →
      suffixFailure cfg N d F hard small target ≤ exp (-2*(deviation:ℝ)^2/k)+exp (intensity-small*log 2)) := by
  let event := fun (out raw : Finset (Edge n)) => if optimumWeight (internalEdges out F) (fun _ => 1) ≤ target ∨
    small≤raw.card ∨ small≤out.card then (1:ℚ) else 0
  have eq := visible_pair_law cfg N d hard event
  have original : suffixFailure cfg N d F hard small target =
      ((mean (rule cfg N d) (fun z=>event (returned hard d z) (rawSelected d z)):ℚ):ℝ) := by
    change ((mean (arrivalBias cfg N d.training) (fun z=>event (returned hard d z) (rawSelected d z)):ℚ):ℝ)=_
    exact_mod_cast eq
  rw [original]
  constructor
  · have b := mean_mono (rule cfg N d) (rule_valid cfg N d rate) (f:=fun z=>event (returned hard d z) (rawSelected d z))
      (g:=fun _=>1) (by intro z; dsimp [event]; split <;> norm_num)
    rw [mean_const] at b; exact_mod_cast b
  · intro cert
    dsimp only [event]; rw [cert.scope]
    exact (one_call cfg N d rate cert.R cert.unseen cert.a cert.rank cert.s cert.space cert.owner cert.cover cert.covered hk
      deviation positive hard small fit target cert.accurate).trans (add_le_add_right (exp_le_exp.mpr (sub_le_sub_right cert.size _)) _)

end MatchingPTAS.Acquisition
