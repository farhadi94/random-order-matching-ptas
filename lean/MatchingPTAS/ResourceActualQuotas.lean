import MatchingPTAS.ResourceKnownController
import Mathlib.Probability.ProbabilityMassFunction.Binomial

/-! # The realized finite known-horizon schedule

These draws depend only on the prescribed relative fractions and the number
of original labels remaining. An empty window executes its ordinary entry
action. Close and freeze are zero-duration public administrative actions.
-/
namespace MatchingPTAS.Resources
open SamplingDriver

inductive Request where
  | boundary
  | random (relative : ℚ)

def groupPlan {k} (g : Fin k) (S : ℕ) (p : ℚ) (t : ℕ→ℕ) : List (Window k × Request) :=
  [(Window.mark g,.random p)] ++
    (List.range S).flatMap (fun i=>[(.reference g i,.random (1/(t i:ℚ))),
      (.candidates g i,.random (1/((t i:ℚ)-1))),(.degrees g i,.random (1/(t i:ℚ))),(.close g i,.boundary)]) ++
    [(.freeze g S,.boundary)]

theorem groupPlan_length {k} (g : Fin k) (S : ℕ) (p : ℚ) (t : ℕ→ℕ) :
    (groupPlan g S p t).length=4*S+2 := by
  have aux (xs : List ℕ) :
      (xs.flatMap (fun i=>[(Window.reference g i,Request.random (1/(t i:ℚ))),
        (.candidates g i,.random (1/((t i:ℚ)-1))),(.degrees g i,.random (1/(t i:ℚ))),(.close g i,.boundary)])).length
      =4*xs.length := by
    induction xs with
    | nil=>simp
    | cons i xs ih=>simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *;omega
  simp only [groupPlan,List.length_append,List.length_cons,List.length_nil,aux,List.length_range];omega

/-- Equal reference and candidate fractions measured from the stage start. -/
theorem equal_pair_fractions {t : ℕ} (large : 2≤t) :
    (1-(1:ℚ)/t)*(1/((t:ℚ)-1))=1/t := by
  have nz : (t:ℚ)≠0 := by exact_mod_cast (show t≠0 by omega)
  have ht : (2:ℚ)≤t := by exact_mod_cast large
  have nz' : (t:ℚ)-1≠0 := by linarith
  field_simp

set_option linter.deprecated false in
noncomputable def quotaDraw (relative : ℚ) (k : ℕ) : PMF (Fin (k+1)) :=
  PMF.binomial ⟨(clippedChance relative:ℝ), by exact_mod_cast le_min (by norm_num : (0:ℚ)≤1) (le_max_left 0 relative)⟩
    (by apply NNReal.coe_le_coe.mp;change (clippedChance relative:ℝ)≤1;exact_mod_cast min_le_left (1:ℚ) (max 0 relative)) k

noncomputable def drawPlan {C : Type} (remaining : ℕ) : List (C×Request)→PMF (List (C×ℕ))
  | []=>PMF.pure []
  | (c,.boundary)::ss=>(drawPlan remaining ss).map (fun xs=>(c,0)::xs)
  | (c,.random p)::ss=>(quotaDraw p remaining).bind
      (fun m=>(drawPlan (remaining-m.val) ss).map (fun xs=>(c,m.val)::xs))

theorem drawnPlan_spec {C : Type} (ss : List (C×Request)) (N : ℕ) (out : List (C×ℕ))
    (h : out∈(drawPlan N ss).support) :
    out.map Prod.fst=ss.map Prod.fst ∧ (out.map Prod.snd).sum≤N := by
  induction ss generalizing N out with
  | nil=>simp [drawPlan] at h;subst out;simp
  | cons req ss ih=>
    obtain ⟨c,_|p⟩ := req
    · change out∈(PMF.map _ _).support at h
      obtain ⟨tail,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      simpa using ih N tail ht
    · change out∈(PMF.bind _ _).support at h
      obtain ⟨m,_,hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨tail,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
      obtain ⟨same,count⟩ := ih (N-m.val) tail ht
      simp only [List.map_cons,List.sum_cons,true_and,same]
      have hm := m.isLt
      omega

/-- One known-length bounded-weight algorithm, including its public geometry,
its random quota distribution, all streaming phases, and its physical EOF. -/
noncomputable def scheduledCopy {n k cap b} (N : ℕ) (groups : List (Fin k)) (stages : Fin k→ℕ)
    (initial : Fin k→ℚ) (size : Fin k→ℕ→ℕ)
    (code : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b)) (allow : Frame n k cap b→Bool) : OnePass n :=
  let plan:=groups.flatMap (fun g=>groupPlan g (stages g) (initial g) (size g))
  knownCopy code colors allow (drawPlan N plan)

end MatchingPTAS.Resources
