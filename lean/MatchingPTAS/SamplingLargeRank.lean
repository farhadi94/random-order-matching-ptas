import MatchingPTAS.SamplingDesignedCertificate
import MatchingPTAS.SamplingAcquisitionConfidence

/-! # Large-rank acquisition from structural input hypotheses

For an arbitrary fixed ordering of candidate labels, the initial reference
sample, every adaptive training update, and the physical archive use a single
joint probability model. All constants are fixed before the graph. The hard
storage limit uses the number of vertices. The smaller, analysis-only limit
controls the realized number of retained original edges.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration EndpointSample LocalPatterns Real
open scoped NNReal Classical
variable {n m u v : ℕ}

def designRisk (g : Design) (e : Labels n m u v) (R d : ℕ) (G : Finset (Edge n)) (r : ℕ)
    (κ : ℚ) (p : ℝ≥0) (hp : p≤1) (F : ℝ) (rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ) :=
  let S := g.stages n
  let C := g.archiveFactor (2*F)
  productMean (fun _ : Fin m=>sampleCoin p hp) (fun w=>
    let z := fun i=>w (e.code (e.marker i))
    let y := fun i=>w (e.code (e.candidate i))
    let X := g.test e R d G r z (rule z)
    X.tapeMean S 0 (fun t=>suffixFailure X.cfg S ((g.data e R d G r y z (rule z) t).input S)
      (e.F R d z (rule z)) (C*n+1) (C*r+1) ((benchmark e.J (e.F R d z (rule z)):ℚ)/33-3*κ*r)))

private theorem sufficient_rank_gate {κ b : ℝ} (hk : 0<κ) (hb : 0<b) (s ℓ r : ℕ)
    (bound : (b+16/κ+1)*(1+ℓ)^max s 1≤r) :
    0<r ∧ b*(1+ℓ)^s≤r ∧ 4*(ℓ:ℝ)≤κ*r/2 := by
  have base : (1:ℝ)≤1+ℓ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have pos : 0<16/κ := by positivity
  have scale : b*(1+ℓ)^s≤(b+16/κ+1)*(1+(ℓ:ℝ))^max s 1 :=
    mul_le_mul (by linarith only [pos]) (pow_le_pow_right₀ base (le_max_left _ _)) (by positivity) (by positivity)
  have cap : (16/κ)*(1+(ℓ:ℝ))≤(b+16/κ+1)*(1+(ℓ:ℝ))^max s 1 := by
    have e : 1+(ℓ:ℝ)≤(1+(ℓ:ℝ))^max s 1 := by simpa only [pow_one] using pow_le_pow_right₀ base (le_max_right s 1)
    exact mul_le_mul (by linarith) e (by positivity) (by positivity)
  have rk := cap.trans bound
  have first : (0:ℝ)<r := (show 0<(16/κ)*(1+(ℓ:ℝ)) by positivity).trans_le rk
  refine ⟨by exact_mod_cast first,scale.trans bound,?_⟩
  have eq : κ*(16/κ)=16 := by field_simp
  nlinarith only [mul_le_mul_of_nonneg_left rk hk.le,congrArg (fun x : ℝ=>x*(1+ℓ)) eq,Nat.cast_nonneg (α:=ℝ) ℓ]

/-- The only input predicates are those defining a matching rank, the sparse
disjoint marker/candidate sets, and the binary local decision rule. -/
theorem large_rank_acquisition_with_design (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) (F : ℝ) (hF : 0<F)
    (κ : ℚ) (hk : 0<κ) (ks : κ≤1/16) (rare : (p:ℝ)≤(κ:ℝ)/16) :
    ∃ (g : Design) (b : ℝ) (s : ℕ), 0<b ∧ DesignValid g F κ ∧
    ∀ {n m u v ℓ : ℕ} (e : Labels n m u v) (G P : Finset (Edge n)), Feasible G P →
    (∀ Q,Feasible G Q→Q.card≤P.card) → e.J⊆G → (u:ℝ)≤F*P.card → 0<ℓ → b*(1+ℓ)^s≤P.card →
    ∀ (rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ), (∀ z w Q,rule z w Q=0 ∨ rule z w Q=1) → (∀ z w,rule z w ∅=1) →
    let C := g.archiveFactor (2*F)
    (∀ y z (t : (g.test e R d G P.card z (rule z)).Tape (g.stages n) 0) h,
      let xs := (g.data e R d G P.card y z (rule z) t).input (g.stages n)
      returned (C*n+1) xs h⊆e.J ∧ (returned (C*n+1) xs h).card≤C*n+1) ∧
    designRisk g e R d G P.card κ p hp' F rule ≤
      (4+5*(n:ℝ)+(g.stages n:ℝ)*(5+4*n))*exp (-(ℓ:ℝ)) +
      (exp (-(κ:ℝ)^2*P.card)+exp (-(P.card:ℝ))) := by
  obtain ⟨g,b,s,hb,ap,bb,rho,ratio,close,expn,cost,inc,top,num,law⟩ := choose_design R d p hp hp' F hF κ hk
  have good : DesignValid g F κ := ⟨ap,bb,rho,ratio,close,expn,cost,inc,top,num⟩
  have kp : (0:ℝ)<κ := by exact_mod_cast hk
  refine ⟨g,b+16/(κ:ℝ)+1,max s 1,by positivity,good,?_⟩
  intro n m u v ℓ e G P feasible maximal sub sparsity hl gate rule binary iso C
  let r := P.card
  let S := g.stages n
  let X z := g.test e R d G r z (rule z)
  let out y z (t : (X z).Tape S 0) := (g.data e R d G r y z (rule z) t).input S
  let Fmask z := e.F R d z (rule z)
  let target z := (benchmark e.J (Fmask z):ℚ)/33-3*κ*r
  let accepted z := g.par.ready R d 1 ℓ r ((κ:ℝ)/3) e.marker z (rule z)
  let start (_ : Fin u→Bool) := (initial n)
  let slack := 2*(ℓ:ℝ)
  let I := g.intensity (2*F)
  let stat := (3+5*n)*exp (-(ℓ:ℝ))+(S:ℝ)*((1+2*n)*exp (-(ℓ:ℝ))+2*(1+n)*exp (-(ℓ:ℝ)))
  let edgeTest y z t := matchingFault g e R d G r ℓ κ y z (rule z) t
  let vertexTest y z t := vertexFault g e R d G r ℓ κ y z (rule z) t
  let Q z := e.coords (e.comp R d z (rule z))
  have ⟨rank,confidence,pay⟩ := sufficient_rank_gate kp hb s ℓ r gate
  have rn := WeightAssembly.comparator_size P feasible.2
  have B : 1≤g.B := (by norm_num : (1:ℚ)≤2).trans bb
  have geo := g.geometry n B rho expn
  have budgets := g.bounds n r κ B rho expn ratio (Nat.cast_nonneg _) num
  have sample (z : Fin u→Bool) (i : ℕ) : 0<(X z).digits i := by change 0<2^_; positivity
  have rate (z : Fin u→Bool) (i : ℕ) : 0≤(X z).cfg.size i :=
    (mul_pos (div_pos ap (zero_lt_one.trans_le (geo.1 0))) (pow_pos (zero_lt_one.trans ratio) _)).le
  have short (z : Fin u→Bool) (i : ℕ) (hi : i<S) : (X z).futureRates (S-i) i≤(κ:ℝ)/128 :=
    g.short_clock (X z) κ (fun _=>rfl) budgets.time i hi
  have selector (z : Fin u→Bool) (y : Fin v→Bool) (sel : ℕ→Cursor n→Finset (Edge n)) :
      (X z).tapeMean S 0 (fun t=> if (X z).prefixDeviates sel (clockThreshold sel ((κ:ℝ)/128) slack)
        S 0 ⟨initial n,e.unread y⟩ t then 1 else 0) ≤ S*exp (-slack/2) :=
    (X z).bounded_prefix_loss S slack ((κ:ℝ)/128) sel (fun i _=>sample z i) (short z) _
  have qsize (z : Fin u→Bool) : ((Q z).card:ℝ)≤r := by
    have h := physical_benchmark e.J (Fmask z)
    rw [show (Q z).card=(e.comp R d z (rule z)).card from e.coords_card _ h.2.1]
    exact_mod_cast maximal _ ⟨h.2.1.trans sub,h.1⟩
  let L := initialThreshold p r ℓ
  have lim : 2*(r:ℝ)*p+slack≤L := Nat.le_ceil _
  have rel (i j) : (e.marker.trans e.code) i≠(e.candidate.trans e.code) j := fun h=>e.separate i j (e.code.injective h)
  have both := jointly_labeled_call p hp' (e.marker.trans e.code) (e.candidate.trans e.code) rel X S (C*n+1) (C*r+1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left C rn) 1) (show 0<2*r by omega)
    (κ*r) (mul_nonneg hk.le (Nat.cast_nonneg r)) (I*r) stat (S*exp (-slack/2)) (S*exp (-slack/2))
    out Fmask target accepted (fun y _=>e.unread y) edgeTest vertexTest Q L r slack qsize lim (fun z i _=>sample z i) rate
    (fun y=>law e G P feasible maximal sub hl sparsity confidence rule binary iso y)
    (fun y z=>selector z y (fun _ _=>e.comp R d z (rule z))) (fun y z=>selector z y (coreEdges (trueCore g e R d z (rule z))))
    (fun y z t ok pass early cmp verts=>on_good_tape g e R d ℓ G P feasible maximal sub F hF.le κ hk ks p rare good rank pay sparsity
      z y (rule z) (binary z) (iso z) t ok pass early cmp verts)
  constructor
  · intro y z t coins
    have goodOut := both.1 y z t coins
    let h := g.data e R d G r y z (rule z) t
    have inc : (h.input S).suffix.toFinset ⊆ (e.unread y).toFinset := h.shrinking (Nat.zero_le S)
    exact ⟨goodOut.1.trans (inc.trans (e.unread_sub y)),goodOut.2⟩
  · have factor : 2*(I+1)≤(C:ℝ) := Nat.le_ceil _
    have scale : 2*(I*r+r)≤(C*r+1:ℕ) := by push_cast; nlinarith only [mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg r : (0:ℝ)≤r)]
    have tails := normalized_hash_tails (2*r) (C*r+1) r κ (I*r) (by omega) (by push_cast; rfl) scale
    have ex : exp (-slack/2)=exp (-(ℓ:ℝ)) := by congr 1;dsimp [slack];ring
    apply both.2.trans
    rw [ex]
    dsimp only [stat]
    push_cast at tails ⊢
    nlinarith only [tails]

theorem large_rank_acquisition (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) (F : ℝ) (hF : 0<F)
    (κ : ℚ) (hk : 0<κ) (ks : κ≤1/16) (rare : (p:ℝ)≤(κ:ℝ)/16) :
    ∃ (g : Design) (b : ℝ) (s : ℕ), 0<b ∧
    ∀ {n m u v ℓ : ℕ} (e : Labels n m u v) (G P : Finset (Edge n)), Feasible G P →
    (∀ Q,Feasible G Q→Q.card≤P.card) → e.J⊆G → (u:ℝ)≤F*P.card → 0<ℓ → b*(1+ℓ)^s≤P.card →
    ∀ (rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ), (∀ z w Q,rule z w Q=0 ∨ rule z w Q=1) → (∀ z w,rule z w ∅=1) →
    let C := g.archiveFactor (2*F)
    (∀ y z (t : (g.test e R d G P.card z (rule z)).Tape (g.stages n) 0) h,
      let xs := (g.data e R d G P.card y z (rule z) t).input (g.stages n)
      returned (C*n+1) xs h⊆e.J ∧ (returned (C*n+1) xs h).card≤C*n+1) ∧
    designRisk g e R d G P.card κ p hp' F rule ≤
      (4+5*(n:ℝ)+(g.stages n:ℝ)*(5+4*n))*exp (-(ℓ:ℝ)) +
      (exp (-(κ:ℝ)^2*P.card)+exp (-(P.card:ℝ))) := by
  obtain ⟨g,b,s,hb,_,ok⟩ := large_rank_acquisition_with_design R d p hp hp' F hF κ hk ks rare
  exact ⟨g,b,s,hb,ok⟩

end MatchingPTAS.Acquisition
