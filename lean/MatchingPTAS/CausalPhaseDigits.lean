import MatchingPTAS.CausalCallCalibration
import MatchingPTAS.ResourceActualQuotas
import MatchingPTAS.TrainingDigits

/-! A reference window with relative probability 1/t followed by a
candidate window with relative probability 1/(t-1) has precisely the
numbered training lemma's categorical digits on every original label. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Concentration Resources ClockHistory
open scoped Classical NNReal
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

private theorem swap_numeric (p : Fin m→PMF A) (q : PMF B) (f : (Fin m→A)→B→ℝ) :
    productMean p (fun x=>oneMean q (f x))=oneMean q (fun b=>productMean p (fun x=>f x b)) := by
  simp only [productMean_explicit,oneMean,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro z _;ring

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem pair_cons (g : A→B→C) (u : A) (v : B) (x : Fin m→A) (y : Fin m→B) :
    (fun (i : Fin (m+1))=>g ((Fin.cons u x : Fin (m+1)→A) i) ((Fin.cons v y : Fin (m+1)→B) i))=
      (Fin.cons (g u v) (fun i=>g (x i) (y i)) : Fin (m+1)→C) := by
  funext i;exact Fin.cases rfl (fun _=>rfl) i

theorem fuse_product (a : PMF A) (b : PMF B) (q : PMF C) (g : A→B→C)
    (one : ∀h : C→ℝ,oneMean a (fun u=>oneMean b (fun v=>h (g u v)))=oneMean q h)
    (m : ℕ) (f : (Fin m→C)→ℝ) :
    productMean (fun _ : Fin m=>a) (fun x=>productMean (fun _ : Fin m=>b) (fun y=>f (fun i=>g (x i) (y i))))=
      productMean (fun _ : Fin m=>q) f := by
  induction m with
  | zero=>simp only [productMean];congr 1;funext i;exact Fin.elim0 i
  | succ m ih=>
    simp only [productMean,pair_cons]
    change oneMean a (fun u=>productMean _ (fun x=>oneMean b (fun v=>productMean _ (fun y=>
      f (Fin.cons (g u v) (fun i=>g (x i) (y i)))))))=_
    simp_rw [swap_numeric]
    have tail (u : A) (v : B) := ih (fun w=>f (Fin.cons (g u v) w))
    simp_rw [tail]
    exact one (fun c=>productMean (fun _ : Fin m=>q) (fun z=>f (Fin.cons c z)))

def firstPhase (a b : Bool) : Option Bool := if a then some true else if b then some false else none

private theorem coin_mass (p : ℚ) (hp : 0≤p ∧ p≤1) (b : Bool) :
    ((Resources.coin p) b).toReal=if b then (p:ℝ) else 1-(p:ℝ) := by
  let q : ℝ≥0:=⟨(p:ℝ),by exact_mod_cast hp.1⟩
  have hq : q≤1:=by change (p:ℝ)≤1;exact_mod_cast hp.2
  rw [calibrated_coin p hp.1 hp.2 q hq rfl]
  cases b with
  | true=>rfl
  | false=>change ((1-q:ℝ≥0):ℝ)=1-(p:ℝ);rw [NNReal.coe_sub hq];rfl

theorem pair_windows_are_digits (m t : ℕ) (big : 2≤t) (f : (Fin m→Option Bool)→ℝ) :
    let p:=(1:ℚ)/t
    let q:=(1:ℚ)/((t:ℚ)-1)
    productMean (fun _ : Fin m=>Resources.coin p) (fun a=>productMean (fun _ : Fin m=>Resources.coin q)
      (fun b=>f (fun i=>firstPhase (a i) (b i))))=
      digitMean m t (fun z=>f (fun i=>pairMark (z i))) := by
  intro p q
  have val : (2:ℚ)≤t:=by exact_mod_cast big
  have pos : (0:ℚ)<t := by linarith
  have pp : 0≤p ∧ p≤1:=⟨by dsimp [p];positivity,(div_le_one pos).mpr (by linarith)⟩
  have tpos : (0:ℚ)<(t:ℚ)-1:=by linarith
  have qq : 0≤q ∧ q≤1:=⟨(div_pos zero_lt_one tpos).le,(div_le_one (by linarith : (0:ℚ)<t-1)).mpr (by linarith)⟩
  have both : p+p≤1:=by dsimp [p];rw [←add_div,div_le_one pos];linarith
  let law:=phaseLaw p p pp.1 pp.1 both
  have mass (x) : (law x).toReal=(Sampling.phaseMass p p x:ℝ):=ENNReal.toReal_ofReal
    (by exact_mod_cast (Sampling.phaseMass_is_probability p p pp.1 pp.1 both).1 x)
  have one (h : Option Bool→ℝ) : oneMean (Resources.coin p) (fun a=>oneMean (Resources.coin q) (fun b=>h (firstPhase a b)))=
      oneMean law h := by
    simp only [oneMean,Fintype.sum_bool,Fintype.sum_option,coin_mass _ pp,coin_mass _ qq,mass,firstPhase,if_false,if_true,
      Bool.false_eq_true,Sampling.phaseMass,Rat.cast_sub,Rat.cast_one]
    have frac : (1-(p:ℝ))*(q:ℝ)=(p:ℝ):=by
      have eq : (1-p)*q=p:=equal_pair_fractions big
      exact_mod_cast eq
    linear_combination (h (some false)-h none)*frac
  rw [fuse_product _ _ law firstPhase one m f]
  exact (two_interval_law (fun _ : Fin m=>(univ:Finset (Fin t))) (fun _=>digits_nonempty (by omega))
    (fun _=>pairMark) p p pp.1 pp.1 both (fun _=>(digit_rates big).1) (fun _=>(digit_rates big).2.1) f).symm

theorem degree_window_is_digit (m t : ℕ) (big : 2≤t) (f : (Fin m→Option Bool)→ℝ) :
    let p:=(1:ℚ)/t
    productMean (fun _ : Fin m=>Resources.coin p) (fun z=>f (fun i=>if z i then some false else none))=
      digitMean m t (fun z=>f (fun i=>degreeMark (z i))) := by
  intro p
  have val : (2:ℚ)≤t:=by exact_mod_cast big
  have pos : (0:ℚ)<t:=by linarith
  have pp : 0≤p ∧ p≤1:=⟨(div_pos zero_lt_one pos).le,(div_le_one pos).mpr (by linarith)⟩
  have sum : (0:ℚ)+p≤1:=by simpa using pp.2
  let law:=phaseLaw 0 p le_rfl pp.1 sum
  have mass (x) : (law x).toReal=(Sampling.phaseMass 0 p x:ℝ):=ENNReal.toReal_ofReal
    (by exact_mod_cast (Sampling.phaseMass_is_probability 0 p le_rfl pp.1 sum).1 x)
  let phase (x : Bool) (_ : Unit) : Option Bool:=if x then some false else none
  have one (h : Option Bool→ℝ) : oneMean (Resources.coin p) (fun u=>oneMean (PMF.pure ()) (fun v=>h (phase u v)))=
      oneMean law h := by
    simp [oneMean,Fintype.sum_option,coin_mass _ pp,mass,phase,Sampling.phaseMass,add_comm]
  have unitMean (k : ℕ) (x : ℝ) : productMean (fun _ : Fin k=>PMF.pure ()) (fun _=>x)=x := by
    induction k with
    | zero=>rfl
    | succ k ih=>simp [productMean,oneMean,ih]
  have const (z : Fin m→Bool) : productMean (fun _ : Fin m=>PMF.pure ()) (fun s=>f (fun i=>phase (z i) (s i)))=
      f (fun i=>if z i then some false else none) :=by
    unfold phase;exact unitMean m (f (fun i=>if z i then some false else none))
  rw [show productMean (fun _ : Fin m=>Resources.coin p) (fun z=>f (fun i=>if z i then some false else none))=_
      from congrArg (productMean (fun _ : Fin m=>Resources.coin p)) (funext (fun z=>(const z).symm)),
    fuse_product _ _ law phase one m f]
  exact (two_interval_law (fun _ : Fin m=>(univ:Finset (Fin t))) (fun _=>digits_nonempty (by omega))
    (fun _=>degreeMark) 0 p le_rfl pp.1 sum (fun _=>by simp [(digit_rates big).2.2.1])
    (fun _=>(digit_rates big).2.2.2) f).symm

end MatchingPTAS.CausalCall
