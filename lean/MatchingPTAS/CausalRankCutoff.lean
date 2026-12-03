import MatchingPTAS.CausalTunedProgram

/-! One rank cutoff controls the finitely many outer and inner parameter
choices, at every confidence level and on every graph. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Acquisition OuterCut

structure RankCutoff where
  coefficient : ℝ
  exponent : ℕ

def RankCutoff.value (g : RankCutoff) (x : ℝ) := g.coefficient*(1+x)^g.exponent

def RankCutoff.combine {ι : Type*} [Fintype ι] (f : ι→RankCutoff) : RankCutoff :=
  ⟨1+∑i,|(f i).coefficient|,univ.sup (fun i=>(f i).exponent)⟩

theorem RankCutoff.dominates {ι : Type*} [Fintype ι] (f : ι→RankCutoff) (i : ι) {x : ℝ} (hx : 0≤x) :
    (f i).value x≤(combine f).value x := by
  have c : (f i).coefficient≤(combine f).coefficient := by
    have le:=single_le_sum (f:=fun j=>|(f j).coefficient|) (by intros;positivity) (mem_univ i)
    change _≤1+_;linarith only [le_abs_self (f i).coefficient,le]
  have p : (1+x)^(f i).exponent≤(1+x)^(combine f).exponent :=
    pow_le_pow_right₀ (by linarith) (le_sup (f:=fun i=>(f i).exponent) (mem_univ i))
  exact mul_le_mul c p (by positivity) (by unfold combine;positivity)

def RankCutoff.poly (b : ℝ) (s : ℕ) : RankCutoff := ⟨b*3^s,s⟩
def RankCutoff.linear (c : ℝ) : RankCutoff := ⟨c,1⟩

theorem RankCutoff.poly_bound (b : ℝ) (hb : 0≤b) (s : ℕ) (x : ℝ) (hx : 0≤x) :
    b*(1+(2*x+2))^s≤(poly b s).value x := by
  have grow : 1+(2*x+2)≤3*(1+x) := by linarith
  have h:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) grow s) hb
  simpa only [poly,value,mul_pow,mul_assoc] using h

def TuningInput.rankGate {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) : RankCutoff :=
  let O:=outerRounds t.gain
  let out:=fun (o : Fin O)=>t.outerAt I o
  let inside:=fun (o : Fin O) (i : Fin I)=>t.innerAt I o i
  let outer:=fun (o : Fin O)=>RankCutoff.combine (fun j : Fin 4=>match j.val with
    | 0=>RankCutoff.poly (out o).ballThreshold (out o).ballPower
    | 1=>RankCutoff.linear (32/(t.gain/(8*W)))
    | 2=>RankCutoff.linear (2/((outerMenu t.ε t.positive W t.weight).seedTail (out o).degree))
    | _=>RankCutoff.linear (2/(outerMenu t.ε t.positive W t.weight).tail))
  let inner:=fun oi : Fin O×Fin I=>RankCutoff.combine (fun j : Bool=>if j then
    RankCutoff.poly (inside oi.1 oi.2).threshold (inside oi.1 oi.2).power else
    RankCutoff.linear (32/(t.tolerance (out oi.1).moment)))
  RankCutoff.combine (Sum.elim (fun (_ : Unit)=>RankCutoff.linear (32*W/(τ:ℝ))) (Sum.elim outer inner))

theorem TuningInput.rank_gate_inner {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (x r : ℝ) (hx : 0≤x)
    (gate : (t.rankGate I).value x≤r) :
    let y:=t.innerAt I o i
    y.threshold*(1+(2*x+2))^y.power≤r ∧ 16*(2*x+2)≤t.tolerance (t.outerAt I o).moment*r := by
  intro y
  have pair:=RankCutoff.dominates _ (Sum.inr (Sum.inr (o,i))) hx |>.trans gate
  have first:=RankCutoff.dominates _ true hx |>.trans pair
  have second:=RankCutoff.dominates _ false hx |>.trans pair
  have pos:=(innerWitness W t.weight (τ:ℝ) t.time t.grid t.duration t.priceTime t.tolerance t.tolPos
    (t.outerAt I o) (t.innerFactor I o i)).choose_spec.choose_spec.choose_spec.1
  have hpos : 0<y.threshold := pos
  have tol:=t.tolPos _ (t.outerAt I o).momentPositive.le
  refine ⟨(RankCutoff.poly_bound _ hpos.le _ _ hx).trans first,?_⟩
  change (32/(t.tolerance (t.outerAt I o).moment))*(1+x)^1≤r at second
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ tol] at second
  linarith only [second]

theorem TuningInput.rank_gate_outer {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) (x r : ℝ) (hx : 0≤x) (gate : (t.rankGate I).value x≤r) :
    let a:=t.outerAt I o
    let m:=outerMenu t.ε t.positive W t.weight
    a.ballThreshold*(1+(2*x+2))^a.ballPower≤r ∧ 16*(2*x+2)≤(t.gain/(8*W))*r ∧
      2*x+2≤m.seedTail a.degree*r ∧ 2*x+2≤m.tail*r := by
  intro a m
  have parent:=RankCutoff.dominates _ (Sum.inr (Sum.inl o)) hx |>.trans gate
  have f:=RankCutoff.dominates _ (0 : Fin 4) hx |>.trans parent
  have g:=RankCutoff.dominates _ (1 : Fin 4) hx |>.trans parent
  have h:=RankCutoff.dominates _ (2 : Fin 4) hx |>.trans parent
  have j:=RankCutoff.dominates _ (3 : Fin 4) hx |>.trans parent
  let mk:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
  let old:=outer_moment (a.seedTime*(a.seedLimit+1)+1+2) mk.prob mk.positive mk.atMostOne
    (((t.outerFactor I o)+1:ℕ):ℝ) (by positivity)
  have bp : 0<a.ballThreshold := old.choose_spec.choose_spec.choose_spec.2.1
  have tol : 0<t.gain/(8*W) := div_pos (outerMenu t.ε t.positive W t.weight).positive (by have := t.weight;positivity)
  have seed : 0<m.seedTail a.degree := (outerMenuRisk t.ε t.positive W t.weight a.degree).1
  have tail:=m.tailPositive
  change (32/(t.gain/(8*W)))*(1+x)^1≤r at g
  change (2/m.seedTail a.degree)*(1+x)^1≤r at h
  change (2/m.tail)*(1+x)^1≤r at j
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ tol] at g
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ seed] at h
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ tail] at j
  exact ⟨(RankCutoff.poly_bound _ bp.le _ _ hx).trans f,by linarith only [g],by linarith only [h],by linarith only [j]⟩

theorem TuningInput.rank_gate_prefix {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (x r : ℝ) (hx : 0≤x) (gate : (t.rankGate I).value x≤r) : 8*W*(2*x+2)≤(τ:ℝ)*r := by
  have early:=RankCutoff.dominates _ (Sum.inl ()) hx |>.trans gate
  change (32*W/(τ:ℝ))*(1+x)^1≤r at early
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ t.grid] at early
  have positive : 0≤(W:ℝ)*(1+x) := mul_nonneg (by positivity) (by linarith)
  nlinarith only [early,positive]

end MatchingPTAS.CausalCall
