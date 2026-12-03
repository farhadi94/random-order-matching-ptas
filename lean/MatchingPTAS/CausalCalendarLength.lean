import MatchingPTAS.CausalCommandPlan
import MatchingPTAS.AcquisitionGeometry
import MatchingPTAS.SamplingDesignedCertificate
import MatchingPTAS.ResourceWindowRun

/-! A graph-independent allocation bounds the whole training prefix, even
with logarithmically many stages inside a group. -/
noncomputable section
namespace MatchingPTAS.CausalCommandPlan
open Finset Resources Acquisition
variable {k : ℕ}

def cost {ι : Type*} (ss : List (ι×Request)) : ℝ := (ss.map (fun x=>(requestFraction x.2:ℝ))).sum

private theorem cost_append {ι : Type*} (a b : List (ι×Request)) : cost (a++b)=cost a+cost b := by
  simp [cost]

private theorem clip_up (p : ℚ) (hp : 0≤p) : (requestFraction (.random p):ℝ)≤(p:ℝ) := by
  change ((min 1 (max 0 p):ℚ):ℝ)≤p
  exact_mod_cast (show min 1 (max 0 p)≤p by rw [max_eq_right hp];exact min_le_right _ _)

private theorem one_stage (g : Fin k) (i t : ℕ) (pos : 0<t) :
    cost [(Window.reference g i,.random (1/(t:ℚ))),(.candidates g i,.random (1/((t:ℚ)-1))),
      (.degrees g i,.random (1/(t:ℚ))),(.close g i,.boundary)]≤4*(1/(t:ℝ)) := by
  have first:=clip_up (1/(t:ℚ)) (by positivity)
  have den : 0≤(t:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast pos)
  have second:=clip_up (1/((t:ℚ)-1)) (by positivity)
  simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast] at first second
  have compare : 1/((t:ℝ)-1)≤2*(1/(t:ℝ)) := by
    by_cases h : t=1
    · subst t;norm_num
    · have two : (2:ℝ)≤t := by exact_mod_cast (show 2≤t by omega)
      have positive : (0:ℝ)<t-1 := by linarith
      field_simp [positive.ne',(by positivity : (0:ℝ)<t).ne']
      all_goals nlinarith
  simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,requestFraction,Rat.cast_zero]
  change (requestFraction (.random (1/(t:ℚ))):ℝ)+((requestFraction (.random (1/((t:ℚ)-1))):ℝ)+
    ((requestFraction (.random (1/(t:ℚ))):ℝ)+(0+0)))≤_
  linarith only [first,second,compare]

theorem group_cost (g : Fin k) (S : ℕ) (p : ℚ) (hp : 0≤p) (t : ℕ→ℕ) (pos : ∀i,0<t i) :
    cost (groupPlan g S p t)≤p+4*∑i∈range S,1/(t i:ℝ) := by
  let stage:=fun i=>[(Window.reference g i,Request.random (1/(t i:ℚ))),(.candidates g i,.random (1/((t i:ℚ)-1))),
      (.degrees g i,.random (1/(t i:ℚ))),(.close g i,.boundary)]
  have stages (N : ℕ) : cost ((List.range N).flatMap stage)≤4*∑i∈range N,1/(t i:ℝ) := by
    induction N with
    | zero=>simp [cost]
    | succ N ih=>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,cost_append,sum_range_succ]
      linarith only [ih,one_stage g N (t N) (pos N)]
  change cost ([(Window.mark g,Request.random p)]++(List.range S).flatMap stage++[(.freeze g S,.boundary)])≤_
  rw [cost_append,cost_append]
  simpa [cost,requestFraction] using add_le_add (clip_up p hp) (stages S)

theorem design_group_cost (j : Fin k) (g : Design) (F : ℝ) (γ p : ℚ) (hp : 0≤p)
    (ok : DesignValid g F γ) (n : ℕ) :
    let geom:=g.physicalGeometry n p
    cost (groupPlan j geom.stages p geom.inverseRate)≤(p:ℝ)+(γ:ℝ)/96 := by
  intro geom
  have eq (i) : geom.inverseRate i=Concentration.dyadicCutoff g.par.exponent (g.level n i):=g.physical_inverse n p i
  have h:=group_cost j (g.stages n) p hp geom.inverseRate (fun i=>by rw [eq];unfold Concentration.dyadicCutoff;positivity)
  simp_rw [eq] at h
  have time:=(ok.numerical n 0 le_rfl).2.2.2.2.2
  have sub:=sum_le_sum_of_subset_of_nonneg (f:=fun i=>1/(Concentration.dyadicCutoff g.par.exponent (g.level n i):ℝ))
    (range_mono (Nat.le_succ (g.stages n))) (fun i _ _=>by positivity)
  change cost (groupPlan j (g.stages n) p geom.inverseRate)≤_
  linarith only [h,sub,time]

end MatchingPTAS.CausalCommandPlan
