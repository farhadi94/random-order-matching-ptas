import MatchingPTAS.ResourceTreeWidth
import MatchingPTAS.CausalColorSlots

/-! # Exactly n fair bits for the vertex-color law used in the outer proof -/
namespace MatchingPTAS.Resources
open Improvement Concentration CausalCall

def vertexBits : (n : ℕ)→CoinPlan (Fin n→Bool) n
  | 0=>.done Fin.elim0
  | n+1=>.request 1 2 (by decide) (by decide) (fun bit=>(vertexBits n).mapPlan (Fin.cons (α:=fun _ : Fin (n+1)=>Bool) bit))

theorem exact_map {X Y : Type} {N : ℕ} (s : CoinPlan X N) (f : X→Y) (g : Y→ℝ) :
    (s.mapPlan f).exactMean g=s.exactMean (fun x=>g (f x)) := by
  induction s with
  | done=>rfl
  | request a d pa pd next ih=>simp only [CoinPlan.mapPlan,CoinPlan.exactMean,ih]

theorem vertex_mean (n : ℕ) (f : (Fin n→Bool)→ℝ) :
    (vertexBits n).exactMean f=productMean (fun _ : Fin n=>fairBit) f := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [vertexBits,CoinPlan.exactMean,exact_map,ih,productMean,oneMean,Fintype.sum_bool,fairBit_mass]
    push_cast;ring

theorem vertex_law (n : ℕ) : (vertexBits n).law=fairVertices n := by
  classical
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' ((vertexBits n).law.apply_ne_top z) ((fairVertices n).apply_ne_top z)).mp
  let event:=fun x : Fin n→Bool=>decide (x=z)
  have e:=tree_event_law (vertexBits n) event
  have atom : ((vertexBits n).law.map event) true=(vertexBits n).law z := by
    simp [PMF.map_apply,event,eq_comm]
  rw [atom] at e
  rw [←e,vertex_mean,←fairVertices_mean]
  simp [oneMean,event]

theorem vertex_width (n w : ℕ) (bit : 0<w) : (vertexBits n).widthBound w := by
  induction n with
  | zero=>trivial
  | succ n ih=>
    exact ⟨by simpa using Nat.pow_le_pow_right (by decide : 0<2) bit,
      fun _=>CoinPlan.width_map _ _ ih⟩

end MatchingPTAS.Resources
