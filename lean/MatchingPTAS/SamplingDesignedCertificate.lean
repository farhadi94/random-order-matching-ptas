import MatchingPTAS.SamplingDesignedSchedule

/-! A complete one-tape hash certificate for the chosen graph-independent
design. The only probabilistic premises are the actual initial, training,
comparison-loss and vertex-incidence-loss tests. -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration EndpointSample LocalPatterns
open scoped NNReal Classical
variable {n m u v : ℕ}

structure DesignValid (g : Design) (F : ℝ) (κ : ℚ) : Prop where
  amount : 0<g.A
  base : 2≤g.B
  rho : 1<g.rho
  ratio : 1<g.ratio
  close : g.ratio≤1+1/16
  exponent : 0<g.par.exponent
  cost : 0<g.par.outlierBound
  reserve : 16+16*(2*F)/(κ:ℝ)≤g.A
  top : ∀ n,(g.top n:ℚ)≤g.degree n 0
  numerical : g.numerical κ

def trueCore (g : Design) (e : Labels n m u v) (R d : ℕ) (z : Fin u→Bool) (rule : Fin n→Finset (Edge n)→ℚ) :=
  eligibleCore g.par.polynomial R d (e.H z) rule

def matchingFault (g : Design) (e : Labels n m u v) (R d : ℕ) (G : Finset (Edge n)) (r ℓ : ℕ)
    (κ : ℚ) (y : Fin v→Bool) (z : Fin u→Bool) (rule : Fin n→Finset (Edge n)→ℚ) (t : (g.test e R d G r z rule).Tape (g.stages n) 0) :=
  let sel := fun (_ : ℕ) (_ : Cursor n)=>e.comp R d z rule
  (g.test e R d G r z rule).prefixDeviates sel (clockThreshold sel ((κ:ℝ)/128) (2*ℓ)) (g.stages n) 0 ⟨initial n,e.unread y⟩ t

def vertexFault (g : Design) (e : Labels n m u v) (R d : ℕ) (G : Finset (Edge n)) (r ℓ : ℕ)
    (κ : ℚ) (y : Fin v→Bool) (z : Fin u→Bool) (rule : Fin n→Finset (Edge n)→ℚ) (t : (g.test e R d G r z rule).Tape (g.stages n) 0) :=
  let sel := coreEdges (trueCore g e R d z rule)
  (g.test e R d G r z rule).prefixDeviates sel (clockThreshold sel ((κ:ℝ)/128) (2*ℓ)) (g.stages n) 0 ⟨initial n,e.unread y⟩ t

def initialThreshold (p : ℝ≥0) (r ℓ : ℕ) := ⌈2*r*(p:ℝ)+2*ℓ⌉₊

def on_good_tape (g : Design) (e : Labels n m u v) (R d ℓ : ℕ) (G P : Finset (Edge n)) (feas : Feasible G P)
    (best : ∀ Q,Feasible G Q→Q.card≤P.card) (sub : e.J⊆G) (F : ℝ) (hF : 0≤F) (κ : ℚ) (hk : 0<κ) (small : κ≤1/16)
    (p : ℝ≥0) (rare : (p:ℝ)≤(κ:ℝ)/16) (valid : DesignValid g F κ)
    (rank : 0<P.card) (slack : 4*(ℓ:ℝ)≤(κ:ℝ)*P.card/2) (sparse : (u:ℝ)≤F*P.card)
    (z : Fin u→Bool) (y : Fin v→Bool) (rule : Fin n→Finset (Edge n)→ℚ) (binary : ∀ w Q,rule w Q=0 ∨ rule w Q=1)
    (isolates : ∀ w,rule w ∅=1) (t : (g.test e R d G P.card z rule).Tape (g.stages n) 0)
    (ready : g.par.ready R d 1 ℓ P.card ((κ:ℝ)/3) e.marker z rule)
    (trained : ¬(g.test e R d G P.card z rule).deviates (g.stages n) 0 ⟨initial n,e.unread y⟩ t)
    (early : ((e.coords (e.comp R d z rule)).filter (fun j=>y j)).card < initialThreshold p P.card ℓ)
    (matched : ¬matchingFault g e R d G P.card ℓ κ y z rule t) (vertices : ¬vertexFault g e R d G P.card ℓ κ y z rule t) :
    let X := g.test e R d G P.card z rule
    let S := g.stages n
    let h := g.data e R d G P.card y z rule t
    HashCertificate X.cfg S (h.input S) (e.F R d z rule) (2*P.card) (κ*P.card)
      ((benchmark e.J (e.F R d z rule):ℚ)/33-3*κ*P.card) (g.intensity (2*F)*P.card) := by
  intro X S h
  apply Classical.choice
  let r := P.card
  let D := g.degree n
  let N := g.level n
  let α := (κ:ℝ)/128
  let t₀ := 2*(ℓ:ℝ)
  let θ := (g.ratio:ℝ)-1
  let H := e.H z
  let Q := e.comp R d z rule
  let C := trueCore g e R d z rule
  let x := tapeMeasurements g.par H e.code h.pair N g.A 1 r
  let E := failures (measureBad x h.cfg S (h.input S) h.R) S
  let a := referenceAccount g.par.polynomial R d H rule E Q r κ
  let Z := coveredVertices P
  let s := referenceSpace Z g.A g.ratio D r ((κ:ℝ)*r/2) 1
  have rp : (0:ℝ)≤r := Nat.cast_nonneg _
  have kp : (0:ℝ)<κ := by exact_mod_cast hk
  have smallR : (κ:ℝ)≤1/16 := by have h : (κ:ℝ)≤((1/16:ℚ):ℝ) := Rat.cast_le.mpr small; norm_num at h ⊢; exact h
  have base : 1≤g.B := (by norm_num : (1:ℚ)≤2).trans valid.base
  have geo := g.geometry n base valid.rho valid.exponent
  have bounds := g.bounds n r κ base valid.rho valid.exponent valid.ratio rp valid.numerical
  have dp (i : ℕ) : 0<D i := zero_lt_one.trans_le (geo.1 i)
  have rates (i : ℕ) : 0<g.size n i := mul_pos (div_pos valid.amount (dp 0)) (pow_pos (zero_lt_one.trans valid.ratio) _)
  have normal (i : ℕ) (hi : i≤S) : g.size n i=g.A/D i := size_at_stage g.A g.ratio D S (fun j _=>dp j) (zero_lt_one.trans valid.ratio) geo.2.1 i hi
  have unit (i : ℕ) : (1:ℝ)≤s.scale i := by
    change (1:ℝ)≤(⌈D i⌉₊:ℝ); exact_mod_cast (geo.1 i).trans (Nat.le_ceil (D i))
  have top : 2*n≤N 0 := by
    have h₀ : (n:ℚ)≤D 0 := (show (n:ℚ)≤g.top n by exact_mod_cast (initialTop_bounds n _ _).1).trans (valid.top n)
    exact Nat.mul_le_mul_left 2 (by exact_mod_cast h₀.trans (Nat.le_ceil (D 0)))
  have inputs : (e.unread y).toFinset⊆G := (e.unread_sub y).trans sub
  have start : X.Admissible 0 ⟨initial n,e.unread y⟩ := by
    refine ⟨e.unread_simple y,inputs,e.separate_unread y z,fun i=>by simp [initial],?_⟩
    exact starting_budget feas best ((Finset.filter_subset _ _).trans inputs) X.weight top
  obtain ⟨hist,few⟩ := tape_history g.par R d 1 S r g.A H G rule e.code N (g.size n) D a s valid.amount rates
    (fun i _=>geo.2.2.2.1 i) (fun i=>zero_le_one.trans (unit i)) (fun i _=>(geo.2.2.2.2 i).le)
    rfl rfl (e.unread y) (e.unread_simple y) t rfl start trained
  have ref := reference_account_bounds g.par.polynomial R d e.marker z rule E Q r κ hk.le binary isolates F sparse (by simpa [r,div_mul_eq_mul_div] using ready.accurate)
  have capQ := physical_benchmark e.J (e.F R d z rule)
  have qSub : Q⊆e.J := capQ.2.1
  have qCap : Q.card≤r := best Q ⟨qSub.trans sub,capQ.1⟩
  have rn : r≤n := WeightAssembly.comparator_size P feas.2
  have hn : 0<n := rank.trans_le rn
  have tp : 0<θ := sub_pos.mpr (by exact_mod_cast valid.ratio)
  have tmax : θ≤1/8 := by
    have hl : (g.ratio:ℝ)≤((1+1/16:ℚ):ℝ) := Rat.cast_le.mpr valid.close
    norm_num at hl
    dsimp [θ];linarith
  have first : (h.cfg.size 0:ℝ)*(∑ w,a.score w)≤θ := by
    have warm : (2*g.A*n/(g.ratio-1):ℚ)≤D 0 := (initialTop_bounds n _ _).2.trans (valid.top n)
    have le : (κ:ℝ)*r≤n := (mul_le_of_le_one_left rp (smallR.trans (by norm_num))).trans (Nat.cast_le.mpr rn)
    have ok := top_scaled_score a.C a.score g.A (g.ratio-1) (D 0) g.ratio ((κ:ℝ)*r) (dp 0) valid.amount.le
      (sub_pos.mpr valid.ratio) warm ref.2.2.2.1 le
    change (physicalSize g.A (D 0) g.ratio 0:ℝ)*_ ≤ (g.ratio:ℝ)-1
    simpa only [Rat.cast_sub,Rat.cast_one] using ok
  have low (i : ℕ) (hi : i<S) := (few i hi).trans (low_weaken (j:=1) rp (geo.2.2.2.1 i))
  have pred := future_counts X S t (e.unread y) C α t₀ (by dsimp [α];positivity) vertices
  have trial := comparison_after_start X S t (e.unread y) Q α t₀ (by dsimp [α];positivity) (by dsimp [t₀];positivity) matched
  have initLost : ((Q \ (e.unread y).toFinset).card:ℝ)≤2*r*(p:ℝ)+2*ℓ := by
    rw [e.missing_original Q qSub y]
    exact (Nat.lt_ceil.mp early).le
  have total := split_early_loss Q (e.unread y).toFinset (h.input S).suffix.toFinset _ _ initLost trial
  have earlyPay : ((Q \ (h.input S).suffix.toFinset).card:ℚ)≤κ*r := by
    have lowQ : (Q.card:ℝ)≤r := by exact_mod_cast qCap
    have sum : 2*r*(p:ℝ)+2*ℓ+(2*α*Q.card+t₀)≤(κ:ℝ)*r := by
      dsimp [α,t₀]
      nlinarith only [slack,mul_le_mul_of_nonneg_right rare rp,mul_le_mul_of_nonneg_left lowQ kp.le,mul_nonneg kp.le rp]
    exact_mod_cast total.trans sum
  obtain ⟨own,vert,cover⟩ := maximum_coordinate_cover G G Subset.rfl r rank hn P feas best le_rfl
  have rt := rounded_rates Z g.A g.ratio D r ((κ:ℝ)*r/2) 1 S valid.amount valid.ratio (fun i _=>geo.1 i) geo.2.1
  have amount (i : ℕ) (hi : i<S) : (g.A:ℝ)≤(h.cfg.size i:ℝ)*(D i:ℝ) := by
    change (g.A:ℝ)≤(g.size n i:ℝ)*(D i:ℝ)
    rw [normal i hi.le,Rat.cast_div,div_mul_cancel₀ _ (by exact_mod_cast (dp i).ne')]
  have budget := certificate_from_history h S a s x hist r κ hk small (2*F) g.A g.rate g.ceiling
    (mul_nonneg (by norm_num) hF)
    valid.reserve θ α t₀ ⟨tp.le,tmax⟩ ⟨by dsimp [α];positivity,le_rfl⟩
    ⟨by dsimp [t₀];positivity,by dsimp [t₀];linarith only [slack]⟩
    (fun i=>size_schedule g.A (D 0) g.ratio i) first bounds.mass bounds.tolerance
    (fun i _=>by change 0≤g.par.outlierBound*r/(N i:ℝ)^1; exact div_nonneg (mul_nonneg valid.cost.le rp) (by positivity)) bounds.ledger
    (e.unread_simple y) (fun i=>(D i:ℝ)) (g.loss n r)
    (fun i _=>by change 0≤1/(dyadicCutoff g.par.exponent (N i):ℚ)*D i/2; have hh := dp i; positivity)
    amount low bounds.low ref.1 ref.2.1 (by exact_mod_cast card_coveredVertices_le P) ref.2.2.1
    ⟨rfl,rfl,rfl,rfl,rfl⟩ ref.2.2.2.1 capQ.1 capQ.2.2.1 qCap earlyPay pred
    (fun f hf=>maximum_covers feas best (inputs hf)) own vert (fun f hf=>cover f (inputs hf))
    (fun i _=>unit i) ⟨rt.2.1,le_rfl⟩ rt.2.2 (fun i _=>⟨by change 0≤(r:ℝ)/(N i:ℝ)^(2*1);positivity,le_rfl⟩)
    (bounds.tails.trans (by nlinarith only [mul_le_mul_of_nonneg_right smallR rp,rp]))
    (by change (⌈D S⌉₊:ℝ)≤(⌈g.B^g.par.exponent⌉₊:ℝ);change (⌈g.degree n (g.stages n)⌉₊:ℝ)≤_; rw [geo.2.2.1]) rfl rfl
  exact ⟨budget⟩

end MatchingPTAS.Acquisition
