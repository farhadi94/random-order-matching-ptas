import MatchingPTAS.SamplingHashCertificate
import MatchingPTAS.SamplingTapeRows
import MatchingPTAS.SamplingPhysicalSpace
import MatchingPTAS.SamplingFinalLedger

/-! # A sufficient event for the concrete acquisition call

The two clock losses in this statement are distinct. The fixed comparison
may lose an edge before the first training stage. The stage-incidence count
starts only after its own start. Both losses are measured against the actual
final suffix.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration
variable {n m k : ℕ}

def certificate_from_history (y : TraceInput n m) (S : ℕ) (a : RankBudget n) (s : SpaceBudget n)
    (x : Measurements n m) (hist : PhysicalHistory y.cfg S (y.input S) y.R a s x)
    (r : ℕ) (κ : ℚ) (hk : 0<κ) (ks : κ≤1/16) (U A J scaleEnd : ℝ) (hU : 0≤U)
    (reserve : 16+16*U/(κ:ℝ)≤A)
    (θ α t : ℝ) (hθ : 0≤θ ∧ θ≤1/8) (hα : 0≤α ∧ α≤(κ:ℝ)/128)
    (preErr : 0≤t ∧ 2*t ≤ (κ:ℝ)*r/2)
    (inc : ∀ i,(y.cfg.size i:ℝ)=(y.cfg.size 0:ℝ)+θ*prefixLoad (fun j=>(y.cfg.size j:ℝ)) i)
    (initial : (y.cfg.size 0:ℝ)*(∑ v,a.score v)≤θ)
    (mass : prefixLoad (fun i=>(y.cfg.size i:ℝ)) S≤1)
    (sumTol : prefixLoad (measureTol x y.cfg) S≤(κ:ℝ))
    (eventPos : ∀ i<S,0≤x.eventCost i)
    (first : (∑ i∈range S,x.eventCost i*(1+3+tailAllowance (fun i=>(y.cfg.size i:ℝ)) s.scale S i))+
      (∑ i∈range S,(y.cfg.size i:ℝ)*measureTail x i)≤(κ:ℝ)*r/2)
    (simple : y.xs.Nodup) (D low : ℕ→ℝ)
    (limit : ∀ i<S,0≤y.cfg.degreeLimit i) (mult : ∀ i<S,A≤(y.cfg.size i:ℝ)*D i)
    (faults : ∀ i<S,((lowRemovalSet (y.postGraph i) (thirdGraph y.cfg y.batch i) (D i) (y.cfg.degreeLimit i)).card:ℝ)≤low i)
    (lowTotal : (∑ i∈range S,low i)≤(κ:ℝ)*r/2)
    (mask : a.C⊆a.F) (lostMask : ((a.F \ a.C).card:ℚ)≤2*κ*r)
    (coverN : (s.Z.card:ℝ)≤2*r) (outside : (a.Cᶜ.card:ℝ)≤U*r)
    (budget : a.cap=3/2 ∧ a.tolerance=κ ∧ a.scoreError=4*κ*r ∧ a.missingLoad=κ*r ∧ a.exceptionLoad=κ*r)
    (ref : ∑ v,|a.score v-eligible a.C v|≤(κ:ℝ)*r)
    (comp : IsMatching a.comparison) (allowed : ∀ e∈a.comparison,e.lo∈a.F ∧ e.hi∈a.F) (rank : a.comparison.card≤r)
    (early : ((a.comparison \ (y.input S).suffix.toFinset).card:ℚ)≤κ*r)
    (future : ∀ i<S,((internalEdges (stage y.cfg S (y.input S) y.R i) a.C \ (y.input S).suffix.toFinset).card:ℝ)≤
      4*α*(internalEdges (stage y.cfg S (y.input S) y.R i) a.C).card+t)
    (cover : ∀ e∈y.xs.toFinset,e.lo∈s.Z ∨ e.hi∈s.Z)
    (owner : Edge n→Fin k) (vertex : Fin k→Fin n) (physical : ∀ e∈y.xs.toFinset,e.Incident (vertex (owner e)))
    (unit : ∀ i≤S,1≤s.scale i) (rate : 0≤s.rateCap ∧ s.rateCap≤J)
    (rateSum : ∀ j≤S, ∑ i ∈ (range S).filter (fun i => i≤j), (y.cfg.size i:ℝ)≤s.rateCap/s.scale j)
    (tail : ∀ i≤S,0≤s.tail i ∧ measureTail x i≤s.tail i)
    (tailSum : (∑ i∈range (S+1),s.tail i)≤r) (last : s.scale S≤scaleEnd)
    (ordinary : s.ordinaryCap=3) (extra : s.exceptional=(κ:ℝ)*r/2) :
    HashCertificate y.cfg S (y.input S) a.F k (κ*r) ((a.comparison.card:ℚ)/33-3*κ*r)
      ((3*(2+U)+2+U*J+J+2*scaleEnd+1)*r) := by
  let d := y.input S
  let G := stage y.cfg S d y.R
  let ledger := (κ:ℝ)*r/2
  have kp : (0:ℝ)<κ := by exact_mod_cast hk
  have kcap : (κ:ℝ)≤1/16 := by
    have h : (κ:ℝ)≤((1/16:ℚ):ℝ) := Rat.cast_le.mpr ks
    norm_num at h ⊢; exact h
  have rp : (0:ℝ)≤r := Nat.cast_nonneg _
  have nn (i : ℕ) : (0:ℝ)≤y.cfg.size i := by exact_mod_cast hist.nonnegative i
  have raw (i : ℕ) : y.R i⊆y.xs.toFinset := y.shrinking (Nat.zero_le i)
  have both (i : ℕ) (_ : i<S) (e : Edge n) (he : e∈G i) : e.lo∈s.Z ∨ e.hi∈s.Z :=
    cover e (raw i (mem_filter.mp he).1)
  have suffix : d.suffix.toFinset⊆y.xs.toFinset := raw S
  have nv : 0≤prefixLoad (measureTol x y.cfg) S := Finset.sum_nonneg (fun i _=>mul_nonneg (nn i) (by exact_mod_cast hist.accuracyNonneg i))
  have zcard : ((s.Z∩a.C).card:ℝ)≤2*r := (show ((s.Z∩a.C).card:ℝ)≤s.Z.card by exact_mod_cast Finset.card_le_card Finset.inter_subset_left).trans coverN
  have tw : 2*t*prefixLoad (fun i=>(y.cfg.size i:ℝ)) S ≤ ledger := by
    exact (mul_le_mul_of_nonneg_left mass (by linarith only [preErr.1] : 0≤2*t)).trans (by simpa [ledger] using preErr.2)
  have led : ledger≤(κ:ℝ)*r/2 := le_rfl
  have admissible := fits_physical_accounts rp kp kcap nv sumTol hθ.1 hθ.2 hα.1 hα.2
    (show (κ:ℝ)*r≤(κ:ℝ)*r by rfl) led zcard tw
  have countCap : 1+prefixLoad (measureTol x y.cfg) S+θ*(2+prefixLoad (measureTol x y.cfg) S)≤3/2 := admissible.1
  have bound : physicalLedgerBound x y.cfg S s.scale θ≤ledger := by
    apply le_trans _ first; apply add_le_add_left; apply Finset.sum_le_sum; intro i hi
    apply mul_le_mul_of_nonneg_left _ (eventPos i (mem_range.mp hi))
    linarith
  obtain ⟨cap,toler,score,missing,exceptional⟩ := budget
  have capR : (a.cap:ℝ)=3/2 := by rw [cap]; norm_num
  have acq := complete_score_ledger y.cfg S d y.R a s x hist both (fun e he=>cover e (suffix he))
    mask comp allowed θ ((κ:ℝ)*r) ledger α t hθ.1 hα.1 inc initial ref bound
    cap.le (by simpa only [capR] using countCap) (by simpa only [toler] using sumTol)
    (by rw [capR,score];push_cast; nlinarith only [admissible.2.1])
    (by rw [exceptional];push_cast;dsimp [ledger];linarith [mul_nonneg kp.le rp]) future
    (by rw [capR,missing];push_cast; have h := admissible.2.2; unfold prefixLoad at h; nlinarith only [h])
    (fun i hi=>zero_lt_one.trans_le (unit i hi)) rate.1 rateSum (fun i hi=>(tail i hi).2)
    (by rw [capR,ordinary];norm_num) extra.ge
  obtain ⟨rankOK,spaceOK,exceptions,normal,badMass⟩ := acq
  have cutoff := realized_cutoff y.cfg S d y.R y.postGraph a r κ hk ledger U A hU reserve outside exceptions
    (fun v hv=>(normal v hv).trans (by rw [capR];norm_num)) badMass (y.simple_third simple) D low
    (fun i hi=>(y.third_subsets S i hi.le).1) (fun i hi=>(y.third_subsets S i hi.le).2)
    hist.nonnegative limit mult faults led lowTotal rank (by rw [toler];exact ⟨hk.le,le_rfl⟩) early lostMask
    score.le missing.le exceptional.le
  have er : s.exceptional≤r := by rw [extra]; nlinarith only [mul_le_mul_of_nonneg_right kcap rp,rp]
  exact ⟨y.R,a,s,owner,vertex,rfl,(fun i hi=>y.shrinking hi),rankOK,spaceOK,
    (fun e he=>physical e (suffix he)),cutoff,
    concrete_intensity S a s r U J scaleEnd rp ordinary coverN outside rate er last unit (fun i hi=>(tail i hi).1) tailSum⟩

end MatchingPTAS.Acquisition
