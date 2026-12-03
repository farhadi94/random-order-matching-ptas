import MatchingPTAS.CausalTunedProgram
import MatchingPTAS.CausalCalendarLength

/-! The whole physical command schedule has small relative length, uniformly
over the number of vertices and all geometric stage counts. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open CausalCommandPlan Resources Acquisition PriceRound OuterCut

theorem inner_valid {W : ℕ} (hW : 0<W) (τ time : ℝ) (hτ : 0<τ) (ht : 0<time)
    (T : ℕ→ℕ) (ξ : ℝ→ℝ) (pos : ∀C,0≤C→0<ξ C) (out : OuterTuning) (F : ℕ) :
    let a:=innerTuning W hW τ time hτ ht T ξ pos out F
    0<a.rate ∧ (a.rate:ℝ)≤time ∧ 0<a.slack ∧ (a.slack:ℝ)≤time ∧
    DesignValid a.design ((F+1:ℕ):ℝ) a.slack := by
  intro a
  let gain:=gain_choice W hW τ time hτ ht
  let marker:=innerMark out ξ pos F gain.choose gain.choose_spec.1 time ht
  exact ⟨marker.valid.1,marker.valid.2.2.1.trans (min_le_left _ _),gain.choose_spec.1,
    gain.choose_spec.2.2.1,(innerWitness W hW τ time hτ ht T ξ pos out F).choose_spec.choose_spec.choose_spec.2.1⟩

theorem outer_rate {W : ℕ} (hW : 0<W) (ε : ℝ) (he : 0<ε) (F : ℕ) (time : ℝ) (ht : 0<time) :
    let a:=outerTuning ε he W hW F time ht
    0<a.rate ∧ (a.rate:ℝ)≤time := by
  let m:=outerMark ε he W hW F time ht
  exact ⟨m.valid.1,m.valid.2.2.1⟩

private theorem clipped (p : ℚ) (hp : 0≤p) : (requestFraction (.random p):ℝ)≤p := by
  change ((min 1 (max 0 p):ℚ):ℝ)≤p
  exact_mod_cast (show min 1 (max 0 p)≤p by rw [max_eq_right hp];exact min_le_right _ _)

theorem TuningInput.duration_bound {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n : ℕ)
    (den : Polynomial ℚ→ℕ→ℕ) :
    let a:=t.program I n den
    cost a.schedule≤(2*a.K)*t.time := by
  intro a
  let st:=fun j=>(a.spec j).stages
  let mark:=fun j=>(a.spec j).initial
  let digits:=fun j=>(a.spec j).inverseRate
  let ops:=commandGroup I (priceSlots W τ) st mark digits
  have full (j : Fin a.K) : cost (groupPlan j (st j) (mark j) (digits j))≤2*t.time := by
    let o:=(coords j).1
    let f:=(coords j).2.1
    change cost (groupPlan j ((a.geometry o f).stages) ((a.geometry o f).initial) ((a.geometry o f).inverseRate))≤_
    by_cases zero : f.val=0
    · let out:=t.outerAt I o
      have eq : a.geometry o f=⟨0,1,2,2,1,out.rate⟩ := by simp only [a,TuningInput.program,if_pos zero,out]
      rw [eq]
      have ok:=outer_rate t.weight t.ε t.positive (t.outerFactor I o) t.time t.duration
      change 0<out.rate ∧ (out.rate:ℝ)≤t.time at ok
      have up:=clipped out.rate ok.1.le
      simpa [groupPlan,cost,requestFraction] using up.trans (ok.2.trans (by linarith only [t.duration]))
    · let y:=t.innerAt I o (f.val-1)
      have eq : a.geometry o f=y.design.physicalGeometry n y.rate := by
        simp only [a,TuningInput.program,if_neg zero,y]
      rw [eq]
      have ok:=inner_valid t.weight (τ:ℝ) t.time t.grid t.duration t.priceTime t.tolerance t.tolPos
        (t.outerAt I o) (t.innerFactor I o (f.val-1))
      have pr : 0<y.rate := ok.1
      have rp : (y.rate:ℝ)≤t.time := ok.2.1
      have sp : (y.slack:ℝ)≤t.time := ok.2.2.2.1
      have h:=design_group_cost j y.design _ y.slack y.rate pr.le ok.2.2.2.2 n
      apply h.trans
      linarith only [rp,sp,t.duration]
  have choice (j : Fin a.K) : cost (ops j)≤2*t.time := by
    have nonneg {ι : Type} (ss : List (ι×Request)) : 0≤cost ss := by
      unfold cost
      apply List.sum_nonneg
      intro x hx;obtain ⟨z,_,rfl⟩:=List.mem_map.mp hx
      exact_mod_cast (requestFraction_unit z.2).1
    unfold ops commandGroup
    split
    · simpa [cost] using (mul_nonneg (by norm_num : (0:ℝ)≤2) t.duration.le)
    · split
      · have g:=full j
        change cost [(Window.mark j,Request.random (mark j))]≤_
        have tail : 0≤cost ((List.range (st j)).flatMap (fun i=>
          [(Window.reference j i,Request.random (1/(digits j i:ℚ))),(.candidates j i,.random (1/((digits j i:ℚ)-1))),
          (.degrees j i,.random (1/(digits j i:ℚ))),(.close j i,.boundary)])++[(.freeze j (st j),.boundary)]) := nonneg _
        simp only [groupPlan,cost,List.map_append,List.sum_append] at g tail ⊢
        linarith only [g,tail]
      · exact full j
  have sum (rows : List (Fin a.K)) : cost (rows.flatMap ops)≤rows.length*(2*t.time) := by
    induction rows with
    | nil=>simp [cost]
    | cons j js ih=>
      simp only [List.flatMap_cons,cost,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
      change cost (ops j)+cost (js.flatMap ops)≤_
      linarith only [ih,choice j]
  simpa [ProgramRecipe.schedule,CausalCommandPlan.program,ops,st,mark,digits,mul_assoc,mul_comm,mul_left_comm] using sum (List.finRange a.K)

end MatchingPTAS.CausalCall
