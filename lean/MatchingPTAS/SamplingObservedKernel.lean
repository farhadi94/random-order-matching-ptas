import MatchingPTAS.SamplingFrozenCallback
import MatchingPTAS.ResourceKernelCertificate

/-! The actual bounded-work scorer can recover the fixed hidden rule
from the labels of this interval alone. A score on an unobserved edge
subset need never agree with the stored callback. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset SamplingDriver LocalPatterns Concentration
open scoped Classical
variable {n k b cap : ℕ}

private theorem coeff_on {E : Type*} [DecidableEq E] {A : Finset E} {f h : Finset E→ℚ}
    (eq : ∀S⊆A,f S=h S) : coeff f A=coeff h A :=
  sum_congr rfl (fun S hs=>congrArg (_ * ·) (eq S (mem_powerset.mp hs)))

private theorem raw_on (P : Polynomial ℚ) (K : ℕ) {A : Finset (Edge n)} {f h : Finset (Edge n)→ℚ}
    (eq : ∀S⊆A,f S=h S) : rawScore P f K A=rawScore P h K A := by
  apply sum_congr rfl
  intro S hs
  apply congrArg (· * _)
  exact coeff_on (fun T ht=>eq T (ht.trans (mem_powerset.mp (mem_filter.mp hs).1)))

theorem integerScore_on_fixed (P : Polynomial ℚ) (K C : ℕ) (exact : ExactKernel P K C) :
    ∀{n} (cfg : Config n) (i : ℕ) (v : Fin n) (records : List (Record n))
      (answer : Finset (Edge n)→Bool) (table : Vector ℚ (cfg.support+1))
      (_tab : ∀j : Fin (cfg.support+1),table[j.val]=P.eval (j.val:ℚ)) {a d : ℕ}
      (_pa : 0<a) (_pd : 0<d) (_ad : a≤d) (_rate : cfg.referenceRate i=(a:ℚ)/d)
      (_score : ∀S⊆(records.map Record.edge).toFinset,cfg.score v S=rawScore P (fun T=>if answer T then 1 else 0) K S^2),
      let program : ScoreKernel := ⟨cfg.radius,cfg.support,K,C,a,d,cfg.candidateRate i,cfg.size i,table⟩
      program.integerScore v records answer=cfg.size i*refEstimate cfg i (records.map Record.edge).toFinset v := by
  intro n cfg i v rows ans table tab a d pa pd ad rate solid program
  let H:=(rows.map Record.edge).toFinset
  let τ (S : Finset (Edge n)):=rawScore P (fun T=>if ans T then 1 else 0) K S^2
  let localCfg:={cfg with score:=fun _=>τ}
  have localRun:=exact localCfg i v rows ans table tab pa pd ad rate (fun _=>rfl)
  apply localRun.trans
  apply congrArg (cfg.size i * ·)
  unfold refEstimate
  apply congrArg (· / cfg.candidateRate i)
  apply sum_congr rfl
  intro Q hQ
  apply congrArg (· / (cfg.referenceRate i)^Q.card)
  apply coeff_on
  intro S hS
  exact (solid S ((hS.trans (mem_powerset.mp (mem_filter.mp hQ).1)).trans (show view H v cfg.radius⊆H from filter_subset ..))).symm

theorem integerScore_on (P : Polynomial ℚ) (K : ℕ) :
    ∃C : ℕ,0<C ∧ ∀{n} (cfg : Config n) (i : ℕ) (v : Fin n) (records : List (Record n))
      (answer : Finset (Edge n)→Bool) (table : Vector ℚ (cfg.support+1))
      (_tab : ∀j : Fin (cfg.support+1),table[j.val]=P.eval (j.val:ℚ)) {a d : ℕ}
      (_pa : 0<a) (_pd : 0<d) (_ad : a≤d) (_rate : cfg.referenceRate i=(a:ℚ)/d)
      (_score : ∀S⊆(records.map Record.edge).toFinset,cfg.score v S=rawScore P (fun T=>if answer T then 1 else 0) K S^2),
      let program : ScoreKernel := ⟨cfg.radius,cfg.support,K,C,a,d,cfg.candidateRate i,cfg.size i,table⟩
      program.integerScore v records answer=cfg.size i*refEstimate cfg i (records.map Record.edge).toFinset v := by
  obtain ⟨C,A,pC,fixed,_⟩:=kernel_certificate P K
  exact ⟨C,pC,integerScore_on_fixed P K C fixed⟩

theorem score_on_price_records (r : TestRecipe k b) (w : Edge n→ℕ) (old : Finset (Edge n)) (unit : Record n→ℕ)
    (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k) (box : Vector (Box (Record n) cap) k)
    (rows : List (Record n)) (hp : 0<r.common) (P : Polynomial ℚ) (K : ℕ) (v : Fin n) :
    let H:=(rows.map Record.edge).toFinset
    physicalOld r cs box rows H=old∩H →
    (∀e∈H,retainedWeight (fun j : Fin k=>box[j.val]) unit e=w e) →
    ∀S⊆H,rootedSquare P (acquisitionRadius r) K (frozenAnswer r w (markSide χ r.cut) (r.seedBits.map (markSide χ)) old) v S=
      rawScore P (fun Q=>if priceAnswer r unit χ cs box rows v Q then 1 else 0) K S^2 := by
  intro H tags wt S subset
  apply congrArg (· ^ 2)
  apply raw_on
  intro Q hQ
  let V:=view Q v (acquisitionRadius r)
  have inc : trim V r.newCutoff⊆H := (filter_subset ..).trans ((show V⊆Q from filter_subset ..).trans (hQ.trans subset))
  have eq : physicalOld r cs box rows (trim V r.newCutoff)=old∩trim V r.newCutoff := by
    rw [physical_old_restrict r cs box rows inc,tags]
    ext e
    simp only [mem_inter]
    have prop:=@inc e
    tauto
  have good:=recover_frozen r w old unit χ cs box rows v V hp eq (fun e he=>wt e (inc he))
  have raw : priceAnswer r unit χ cs box rows v V=priceAnswer r unit χ cs box rows v Q :=
    priceAnswer_raw_view r unit χ cs box rows Q v hp
  rw [raw] at good
  exact good.symm

end MatchingPTAS.Resources
