import MatchingPTAS.WeightRouterRun

/-! Replacing the analytical weight-bank transition by the numerical
router at every original input preserves the complete law of the
underlying bounded-range copies. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset UnknownLength
variable {n b : ℕ}

def coupledStep (A : Labeled n) (s : State (Key b) A.core.State×RouterState b) (x : Record n) :=
  let r:=serialUpdate b s.2.keys s.2.high x
  (operateBank A x s.1 r.result).map (fun u=>(u,observe s.2 x))

def numericalRun (b : ℕ) (A : Labeled n) (q : List (Record n)) :=
  q.foldl (fun prior x=>prior.bind (fun p=>coupledStep A p x))
    (PMF.pure ((start : State (Key b) A.core.State),(⟨0,[],0⟩ : RouterState b)))

theorem physical_weight_run (hb:1<b) (hn:0<n) (A : Labeled n) (B : ℕ)
    (q : List (Record n)) (fit : ∀x∈q,recordBound B x) :
    numericalRun b A q=(run (rules n b) A.core.start (step A) q).map (fun s=>(s,routeInput b q)) := by
  induction q using List.reverseRecOn with
  | nil=>simp [numericalRun,run,routeInput,PMF.pure_map]
  | append_singleton q x ih=>
    have bounds:∀y∈q,recordBound B y:=fun y hy=>fit y (List.mem_append_left _ hy)
    let h:=routeInput b q
    let l:=shape (rules n b) q
    have plan:=unknown_range_trace hb hn B q bounds
    have on (s : State (Key b) A.core.State) (ok:s∈(run (rules n b) A.core.start (step A) q).support) :
        coupledStep A (s,h) x=((machine b hb A).step s x).map (fun u=>(u,observe h x)):=by
      have same:=shape_law (rules n b) A.core.start (step A) q s ok
      have maxeq : h.high=s.layout.maximum:=plan.1.trans (congrArg Layout.maximum same.symm)
      have keys : h.keys.toFinset=s.layout.keys:=plan.2.1.trans (congrArg Layout.keys same.symm)
      have positive:0≤s.layout.maximum:=by rw [same];exact max_nonneg q
      have equal:=operational_update hb A s x h.keys plan.2.2.1 keys positive
      unfold coupledStep
      dsimp only
      rw [maxeq,equal] <;> rfl
    have cast : routeInput b (q++[x])=observe h x:=by simp [routeInput,h,List.foldl_append]
    rw [run_append,PMF.map_bind,cast]
    conv_lhs => rw [numericalRun,List.foldl_append];simp only [List.foldl_cons,List.foldl_nil]
    change (numericalRun b A q).bind (fun p=>coupledStep A p x)=_
    rw [ih bounds,PMF.bind_map]
    exact on_support_public _ _ _ on

end MatchingPTAS.WeightBlocks
