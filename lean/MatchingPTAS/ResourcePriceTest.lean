import MatchingPTAS.ResourcePriceGrid
import MatchingPTAS.CausalHashLaw
import MatchingPTAS.ImprovementSeedRadiusData

/-! # End-to-end agreement with the analytic local threshold test -/
namespace MatchingPTAS.Resources
open Finset Improvement LocalPatterns OuterCut PriceRound CausalCall EligibilityStability
variable {n k cap b W : ℕ}

theorem seed_weights_on (H : Finset (Edge n)) (w u : Edge n→ℕ) (L : ℕ) (bits : List (Fin n→Bool))
    (eqw : ∀e∈H,w e=u e) : seedOutput H w L ∅ bits=seedOutput H u L ∅ bits := by
  ext e
  have emp : Feasible H ∅ := ⟨empty_subset _,isMatching_empty⟩
  have refl (r : ℕ) (xs : List (Fin n→Bool)) : List.Forall₂ (colorsAgree H e.lo r) xs xs := by
    induction xs with
    | nil=>exact .nil
    | cons z zs ih=>exact .cons (fun _ _=>rfl) ih
  have h:=seedOutput_data H w u bits bits L e.lo 0 ∅ ∅ emp emp (fun _ _ _ _=>Iff.rfl)
    (fun _ _ f hf _=>eqw f hf)
    (refl _ _)
  exact h e.lo (by simp [ball]) e (.inl rfl)

private theorem price_weights_on (B : Finset (Edge n)) (w u : Edge n→ℕ) (t : ℕ)
    (W step reg penalty : ℝ) (eqw : ∀e∈B,w e=u e) :
    Price.priceIterates B (fun e=>(w e:ℝ)) W step reg penalty t =
      Price.priceIterates B (fun e=>(u e:ℝ)) W step reg penalty t := by
  have ag (l : ℕ) (v : Fin n) : Price.agreeToDepth B B (fun e=>(w e:ℝ)) (fun e=>(u e:ℝ)) l v := by
    induction l generalizing v with
    | zero=>trivial
    | succ l ih=>exact ⟨rfl,fun f hf=>congrArg (fun t : ℕ=>(t:ℝ)) (eqw f (mem_filter.mp hf).1),ih _,fun _ _=>ih _⟩
  funext v;exact Price.priceIterates_local B B _ _ W step reg penalty t v (ag t v)

theorem series_callback (s : InnerSeries n k cap W) (pos : 0<W) (τ : ℚ) (τp : 0<τ) (steps : ℕ→ℕ)
    (i : ℕ) (p : Test W (τ:ℝ)) (base : TestRecipe k b) (χ : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (boxes : Vector (Box (Record n) cap) k) (units : Record n→ℕ)
    (rows : List (Record n)) (T : Finset (Edge n)) (v : Fin n)
    (side : markSide χ base.cut=s.side) (tapes : base.seedBits.map (markSide χ)=s.zs)
    (dold : base.oldCutoff=s.d) (long : base.seedLimit=s.L)
    (lbin : base.left=p.1.val) (rbin : base.right=p.2.val)
    (fresh : trim T (s.degree i)=(s.data pos i).K₀)
    (old : physicalOld base cs boxes rows (trim T (s.degree i))=clear s.X (s.H ∩ (s.data pos i).K₀))
    (weight : ∀e∈(s.data pos i).K₀,retainedWeight (fun j : Fin k=>boxes[j.val]) units e=s.w e) :
    priceAnswer (installGrid base W (s.degree i) τ (steps (s.degree i))) units χ cs boxes rows v T =
      vertexTest (s.data pos i) (τ:ℝ) p (testPrices s pos (τ:ℝ) steps i) v := by
  let a:=s.data pos i
  let d:=s.degree i
  let r:=installGrid base W d τ (steps d)
  let w:=retainedWeight (fun j : Fin k=>boxes[j.val]) units
  let H:=trim (clear s.X (s.H∩a.K₀)) s.d
  have Hsub : H⊆a.K₀ := fun e he=>(mem_inter.mp (mem_filter.mp (mem_filter.mp he).1).1).2
  have seed:=seed_weights_on H w s.w s.L s.zs (fun e he=>weight e (Hsub he))
  have F : a.F'=free (seedOutput H s.w s.L ∅ s.zs) s.side := by
    change eligible _ (clear (s.Z i) (clear s.X s.H)) _ _=_
    rw [←reapply_old_censor s.H (s.K i) s.X (s.Z i) (s.H_sub i)]
    exact eligible_seed _ _ _ _ _ _
  have rates:=installed_grid base W d τ (steps d) pos τp
  have spec:=priceAnswer_spec r units χ cs boxes rows v T rates.1
  change priceAnswer r units χ cs boxes rows v T=true ↔ _ at spec
  have old' : physicalOld r cs boxes rows (trim T r.newCutoff)=clear s.X (s.H ∩ a.K₀) := old
  have P:=price_weights_on a.view w s.w (steps d) W (1/(4*(τ:ℝ)/W+(1/(τ:ℝ))*d)) (4*(τ:ℝ)/W) (1/(τ:ℝ))
    (fun e he=>weight e (mem_filter.mp he).1)
  change priceAnswer r units χ cs boxes rows v T=_
  apply Bool.eq_iff_iff.mpr
  rw [spec]
  simp only [vertexTest,decide_eq_true_eq]
  change _ ↔ v∈a.F' ∧ _
  have active : free (seedOutput (trim (physicalOld r cs boxes rows (trim T r.newCutoff)) r.oldCutoff)
      w r.seedLimit ∅ (r.seedBits.map (markSide χ))) (markSide χ r.cut)=a.F' := by
    rw [old']
    change free (seedOutput (trim (clear s.X (s.H∩a.K₀)) base.oldCutoff) w base.seedLimit ∅
      (base.seedBits.map (markSide χ))) (markSide χ base.cut)=a.F'
    rw [dold,long,tapes,side]
    change free (seedOutput H w s.L ∅ s.zs) s.side=_
    rw [seed,F]
  rw [active]
  apply and_congr_right'
  have χeq : markSide χ r.cut=s.side := side
  rw [χeq]
  change Price.priceIterates (select (trim T d) a.F' s.side) (fun e=>(w e:ℝ)) W
    ((r.step:ℝ)/r.common) ((r.reg:ℝ)/r.common) ((r.penalty:ℝ)/r.common) (steps d) v ≤
    min (W:ℝ) ((((if s.side v then base.left else base.right):ℕ):ℝ)*(τ:ℝ)) ↔ _
  have fresh' : trim T d=a.K₀ := fresh
  rw [fresh',rates.2.1,rates.2.2.1,rates.2.2.2]
  change Price.priceIterates a.view (fun e=>(w e:ℝ)) W _ _ _ (steps d) v≤_ ↔ _
  rw [P,lbin,rbin]
  change testPrices s pos (τ:ℝ) steps i v≤ min (W:ℝ)
    ((((if s.side v then p.1.val else p.2.val):ℕ):ℝ)*(τ:ℝ)) ↔
      testPrices s pos (τ:ℝ) steps i v≤ min (W:ℝ) ((((if s.side v then p.1 else p.2).val:ℕ):ℝ)*(τ:ℝ))
  cases s.side v <;> rfl

end MatchingPTAS.Resources
