import MatchingPTAS.CausalPrefixTrace
import MatchingPTAS.QuotaPrefixTail

/-! Exact prefix observable and its comparison with the exponential-moment
lottery. Private votes, guard outcomes and replay operations cannot change
which original edges the clock has already consumed. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
variable {n k b cap : ℕ} {J : Type}

def clockPair (G : GraphInput n) (ss : List (J×Request)) :=
  G.uniformOrder.bind (fun xs=>(drawPlan G.records.card ss).map (fun q=>(q,xs)))

private theorem pure_on {X Y : Type} (q : PMF X) (f : X→Y) (v : Y)
    (eq : ∀u∈q.support,f u=v) : q.map f=PMF.pure v := by
  calc
    q.map f=q.bind (fun _=>PMF.pure v) := by
      unfold PMF.map
      ext y
      simp only [PMF.bind_apply]
      apply tsum_congr
      intro x
      by_cases h : x∈q.support
      · simp only [Function.comp_apply,eq x h]
      · simp [(q.apply_eq_zero_iff x).mpr h]
    _ = _ := PMF.bind_const q _

theorem actual_prefix (G : GraphInput n) (ss : List (Window k×Request)) (c : CopyCode n k cap b)
    (colors : PMF (Vector (Finset (Fin n)) b)) (guard : Frame n k cap b→Bool) (obs : Extraction k b) (r : ℝ) :
    (traceSampleLaw c colors guard ss G obs r).map SampledRun.prefixEdges=
      (clockPair G ss).map (fun u=>edgeSet (entered u.1 u.2).toFinset) := by
  unfold traceSampleLaw originalHistoryLaw clockPair
  simp only [PMF.map_bind,PMF.map_comp]
  congr 1;funext xs;congr 1;funext plan
  apply pure_on
  intro h hh
  have exactRows:=history_prefix c colors guard plan xs h hh
  have proj (f : Option (Frame n k cap b)) (ex : TraceExtras n) : (liftFrame G f ex).prefixEdges=ex.prefixEdges := by
    cases f <;> simp only [liftFrame]
    split <;> rfl
  change (liftFrame G h.current _).prefixEdges=_
  rw [proj]
  change edgeSet (h.reverseEvents.reverse.flatMap trainingRows).toFinset=_
  rw [exactRows];rfl

def quotaHits (A : Finset (Record n)) : List (J×ℕ)→List (Record n)→ℕ
  | [],_=>0
  | (_,t)::rest,xs=>((xs.take t).toFinset∩A).card+quotaHits A rest (xs.drop t)

theorem entered_hits (A : Finset (Record n)) (p : List (J×ℕ)) (xs : List (Record n)) :
    ((entered p xs).toFinset∩A).card≤quotaHits A p xs := by
  induction p generalizing xs with
  | nil=>simp [entered,quotaHits]
  | cons z ps ih=>
    rcases z with ⟨j,t⟩
    simp only [entered,quotaHits,List.toFinset_append,union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (ih (xs.drop t)) _)

private theorem block_power (A : Finset (Record n)) (x : ℝ) (qs : List (Record n)) :
    addPrefix (compWeight A) x qs=x*(2:ℝ)^(qs.toFinset∩A).card := by
  have eq : qs.toFinset.filter (fun u=>u∈A)=qs.toFinset∩A := by ext;simp
  simp [addPrefix,compWeight,←prod_filter,eq]

theorem clock_power (G : GraphInput n) (A : Finset (Record n)) (ss : List (J×Request)) :
    prefixLottery G A ss=(clockPair G ss).map (fun z=>(2:ℝ)^quotaHits A z.1 z.2) := by
  have run (p : List (J×ℕ)) (xs : List (Record n)) (x : ℝ) :
      clocked (fun (_ : J)=>addPrefix (compWeight A)) (fun y _=>PMF.pure y) p x xs=
        PMF.pure (x*(2:ℝ)^quotaHits A p xs) := by
    induction p generalizing xs x with
    | nil=>simp [clocked,quotaHits]
    | cons z rest ih=>rcases z with ⟨j,t⟩;simp [clocked,quotaHits,ih,block_power,pow_add,mul_assoc]
  unfold prefixLottery clockPair
  simp only [PMF.map_bind,PMF.map_comp,run,one_mul]
  rfl

theorem reached_records {G : GraphInput n} {ss : List (J×Request)} {z} (hz : z∈(clockPair G ss).support) :
    (entered z.1 z.2).toFinset⊆G.records := by
  have sub (p : List (J×ℕ)) (xs : List (Record n)) : (entered p xs).toFinset⊆xs.toFinset := by
    induction p generalizing xs with
    | nil=>simp [entered]
    | cons y ys ih=>
      rcases y with ⟨j,t⟩;simp only [entered,List.toFinset_append]
      apply union_subset
      · intro x hx;exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
      · intro x hx;exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp (ih _ hx)))
  obtain ⟨xs,order,hw⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨p,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hw
  have perm:=(G.uniformOrder_support xs).mp order
  intro x hx;exact mem_toList.mp (perm.mem_iff.mp (List.mem_toFinset.mp (sub p xs hx)))

end MatchingPTAS.CausalCall
