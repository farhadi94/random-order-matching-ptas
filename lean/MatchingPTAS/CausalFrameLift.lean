import MatchingPTAS.CausalKnownSuccess
import MatchingPTAS.ResourceProvenance

/-! Lift a physical run, carrying only its EOF frame and arbitrary auxiliary
clocks/coins, to the comparison space. Retention provenance follows from
the program's transition invariant and the original uniform order. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources
open scoped Classical
variable {n k cap b : ℕ}

theorem frame_records (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (q : PMF (List (Window k × ℕ))) (G : GraphInput n)
    (s : Frame n k cap b) (possible : some s∈(frameLaw c colors guard q G).support) :
    ∀x∈retained (bankOf s.boxes),x∈G.records := by
  obtain ⟨xs,order,h⟩:=(PMF.mem_support_bind_iff _ _ _).mp possible
  obtain ⟨st,hs,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp h
  have src:=known_frame_provenance guard c colors q xs st hs s eq
  have perm:=(G.uniformOrder_support _).mp order
  intro x hx
  obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp hx
  exact Finset.mem_toList.mp (perm.mem_iff.mp ((src j).1 x hj))

structure TraceExtras (n : ℕ) where
  samples : ℕ → OuterSamples n
  prefixEdges : Finset (Edge n)
  scale : ℝ

def liftFrame (G : GraphInput n) (f : Option (Frame n k cap b)) (extra : TraceExtras n) :
    SampledRun n k cap b G :=
  let fallback : SampledRun n k cap b G:=
    {stopped:=true,finalFrame:=emptyFrame (Vector.replicate b ∅)
     source:=by simp [retained,bankOf,emptyFrame,Box.rows]
     samples:=extra.samples,prefixEdges:=extra.prefixEdges,scale:=extra.scale}
  match f with
  | none=>fallback
  | some s=>if rows : ∀x∈retained (bankOf s.boxes),x∈G.records then
    {stopped:=false,finalFrame:=s,source:=rows,samples:=extra.samples,prefixEdges:=extra.prefixEdges,scale:=extra.scale}
    else fallback

theorem liftFrame_observed (G : GraphInput n) (f : Option (Frame n k cap b)) (extra : TraceExtras n)
    (rows : ∀s,f=some s → ∀x∈retained (bankOf s.boxes),x∈G.records) :
    (liftFrame G f extra).observed=f := by
  cases f with
  | none=>rfl
  | some s=>simp only [liftFrame,dif_pos (rows s rfl)];rfl

/-- For any choice of auxiliary observations on a joint execution of the
physical frame law, there is an augmented law with exactly that EOF
marginal, including discarded copies. -/
theorem lift_frame_law {Ω : Type} (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (q : PMF (List (Window k × ℕ))) (G : GraphInput n)
    (p : PMF Ω) (f : Ω → Option (Frame n k cap b)) (extra : Ω → TraceExtras n)
    (actual : p.map f=frameLaw c colors guard q G) :
    (p.map (fun ω=>liftFrame G (f ω) (extra ω))).map SampledRun.observed=frameLaw c colors guard q G := by
  rw [PMF.map_comp,←actual]
  have same (ω) (hω : ω∈p.support) : (liftFrame G (f ω) (extra ω)).observed=f ω := by
    apply liftFrame_observed
    intro s eq
    apply frame_records c colors guard q G s
    rw [←actual]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ω,hω,eq⟩
  apply PMF.ext; intro out
  rw [PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro ω
  by_cases hω : ω∈p.support
  · simp [same ω hω]
  · simp [(p.apply_eq_zero_iff ω).mpr hω]

end MatchingPTAS.CausalCall
