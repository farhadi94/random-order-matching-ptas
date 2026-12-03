import MatchingPTAS.StageHistory

/-! Conditional on the complete past, unrevealed clocks range independently
over a rectangle. Classifying each clock into the two intervals or the
remainder gives the estimator's exact joint categorical law. The classifier
may depend on the physical label, as when a stored edge uses a fresh clock. -/
noncomputable section
namespace MatchingPTAS.ClockHistory
open Finset Concentration
variable {m : ℕ} {T B : Type*} [Fintype B] [DecidableEq B]

theorem rectangle_pushforward (allowed : Fin m → Finset T) (phase : Fin m → T → B)
    (μ : Fin m → PMF B)
    (rate : ∀ i b, (((allowed i).filter (fun a => phase i a=b)).card:ℝ)/(allowed i).card = (μ i b).toReal)
    (f : (Fin m → B) → ℝ) :
    (∑ ω ∈ Fintype.piFinset allowed, f (fun i => phase i (ω i)))/(Fintype.piFinset allowed).card = productMean μ f := by
  classical
  let see := fun (ω : Fin m → T) i => phase i (ω i)
  let fiber := fun (z : Fin m → B) i => (allowed i).filter (fun a => phase i a=z i)
  have fibers (z : Fin m → B) : (Fintype.piFinset allowed).filter (fun ω => see ω=z) = Fintype.piFinset (fiber z) := by
    ext ω
    simp only [mem_filter,Fintype.mem_piFinset,funext_iff,see,fiber]
    exact ⟨fun ⟨ha,hz⟩ i => ⟨ha i,hz i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  have atom z : ((Fintype.piFinset (fiber z)).card:ℝ)/(Fintype.piFinset allowed).card = ∏ i,(μ i (z i)).toReal := by
    rw [Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun i _ => rate i (z i))
  have numerator (z : Fin m → B) : (∑ ω∈Fintype.piFinset allowed, if see ω=z then f z else 0) =
      ((Fintype.piFinset (fiber z)).card:ℝ)*f z := by rw [← Finset.sum_filter,fibers,Finset.sum_const,nsmul_eq_mul]
  have expand ω : f (see ω) = ∑ z, if see ω=z then f z else 0 := by simp
  change (∑ ω∈Fintype.piFinset allowed, f (see ω))/_ = _
  conv_lhs => enter [1,2,ω]; rw [expand]
  rw [Finset.sum_comm]; simp_rw [numerator]; rw [Finset.sum_div,productMean_explicit]
  apply Finset.sum_congr rfl
  intro z _
  rw [← atom]
  ring

/-- Only the two interval lengths have to be supplied. The probability of
the third category follows from partitioning the remaining clock values. -/
theorem two_interval_law (allowed : Fin m → Finset T) (possible : ∀ i,(allowed i).Nonempty)
    (phase : Fin m → T → Option Bool) (a b : ℚ) (ha : 0≤a) (hb : 0≤b) (hab : a+b≤1)
    (first : ∀ i, (((allowed i).filter (fun x => phase i x=some true)).card:ℝ) = (a:ℝ)*(allowed i).card)
    (second : ∀ i, (((allowed i).filter (fun x => phase i x=some false)).card:ℝ) = (b:ℝ)*(allowed i).card)
    (f : (Fin m → Option Bool) → ℝ) :
    (∑ ω∈Fintype.piFinset allowed,f (fun i => phase i (ω i)))/(Fintype.piFinset allowed).card =
      productMean (fun _ => phaseLaw a b ha hb hab) f := by
  apply rectangle_pushforward
  intro i s
  have total : 0<((allowed i).card:ℝ) := by exact_mod_cast (possible i).card_pos
  have law (o : Option Bool) : (phaseLaw a b ha hb hab o).toReal = (Sampling.phaseMass a b o:ℝ) :=
    ENNReal.toReal_ofReal (by exact_mod_cast (Sampling.phaseMass_is_probability a b ha hb hab).1 o)
  rw [law,div_eq_iff total.ne']
  cases s with
  | some k => cases k
              · exact second i
              · exact first i
  | none =>
    have complete := Finset.card_eq_sum_card_fiberwise (s:=allowed i) (t:=Finset.univ) (f:=phase i) (by simp)
    simp [Fintype.sum_option] at complete
    have eq : ((allowed i).card:ℝ) =
        (((allowed i).filter (fun x => phase i x=none)).card:ℝ)+
        ((((allowed i).filter (fun x => phase i x=some true)).card:ℝ)+
         (((allowed i).filter (fun x => phase i x=some false)).card:ℝ)) := by exact_mod_cast complete
    simp only [Sampling.phaseMass,Rat.cast_sub,Rat.cast_one]
    nlinarith only [eq,first i,second i]

end MatchingPTAS.ClockHistory
