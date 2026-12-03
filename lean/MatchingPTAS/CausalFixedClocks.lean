import MatchingPTAS.CausalEagerHistory
import MatchingPTAS.CausalMarkedHistory

/-! Independent clock windows conditionally on any fixed immutable ticket
table, including all callbacks and all private replay on earlier records. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PrefixOrders Resources Concentration
variable {n k cap b m : ℕ} {S Γ J : Type}

def cellProcessor (visit : J → S → List (Record n) → S) (st : List J × S) (xs : List (Record n)) :=
  match st.1 with | []=>([],st.2) | j::rest=>(rest,visit j st.2 xs)

def clocked (visit : J → S → List (Record n) → S) (finish : S → List (Record n) → PMF Γ) :
    List (J × ℕ) → S → List (Record n) → PMF Γ
  | [],s,xs=>finish s xs
  | (j,k)::ss,s,xs=>clocked visit finish ss (visit j s (xs.take k)) (xs.drop k)

private theorem mean_at_zero (r s : ℕ) (f : ℕ → ℝ) : binomialMean 0 r s f=f s := by
  induction r generalizing s with
  | zero=>rfl
  | succ r ih=>simp [binomialMean,ih]

private theorem clock_pay (visit : J → S → List (Record n) → S) (finish : S → List (Record n) → PMF Γ)
    (ss : List (J × Request)) (s : S) (xs : List (Record n)) (A : Set Γ) :
    (((drawPlan xs.length ss).bind (fun p=>clocked visit finish p s xs)).toOuterMeasure A).toReal=
      windowRun (cellProcessor visit) (fun st tail=>((finish st.2 tail).toOuterMeasure A).toReal)
        (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,s) xs := by
  induction ss generalizing s xs with
  | nil=>simp [drawPlan,clocked,windowRun,PMF.pure_bind]
  | cons z ss ih=>
    obtain ⟨j,_|p⟩:=z
    · simp only [drawPlan,PMF.bind_map,Function.comp_def,clocked,List.take_zero,List.drop_zero,
        List.map_cons,windowRun,requestFraction,Rat.cast_zero,mean_at_zero]
      exact ih _ _
    · simp only [drawPlan,PMF.bind_bind,PMF.bind_map,Function.comp_def,clocked,List.map_cons,windowRun,requestFraction]
      rw [finite_bind_event]
      unfold oneMean
      rw [←quota_draw_mean (clippedChance p) (requestFraction_unit (.random p)).1 (requestFraction_unit (.random p)).2]
      apply sum_congr rfl;intro i _
      have same : quotaDraw (clippedChance p) xs.length=quotaDraw p xs.length := by
        have h : 0≤clippedChance p ∧ clippedChance p≤1:=requestFraction_unit (.random p)
        have idem : clippedChance (clippedChance p)=clippedChance p := by
          change min 1 (max 0 (clippedChance p))=clippedChance p
          rw [max_eq_right h.1,min_eq_right h.2]
        simp only [quotaDraw,idem]
      rw [same];congr 1
      simpa only [List.length_drop,cellProcessor,requestFraction] using ih (visit j s (xs.take i.val)) (xs.drop i.val)

theorem arbitrary_clock_observable (visit : J → S → List (Record n) → S) (finish : S → List (Record n) → PMF Γ)
    (ss : List (J × Request)) (start : S) (G : GraphInput n) (A : Set Γ) :
    ((G.uniformOrder.bind (fun xs=>(drawPlan G.records.card ss).bind (fun p=>clocked visit finish p start xs))).toOuterMeasure A).toReal=
      markedRun (cellProcessor visit) (fun st tail=>((finish st.2 tail).toOuterMeasure A).toReal)
        (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,start) G.records := by
  let K:=fun xs=>(drawPlan G.records.card ss).bind (fun p=>clocked visit finish p start xs)
  change ((G.uniformOrder.bind K).toOuterMeasure A).toReal=_
  rw [←window_run_law,PMF.toOuterMeasure_bind_apply,
    tsum_eq_sum (s:=G.orders) (fun xs hx=>show G.uniformOrder xs * (K xs).toOuterMeasure A=0 by
      rw [(G.uniformOrder.apply_eq_zero_iff xs).mpr (fun hs=>hx ((G.mem_orders _).mpr ((G.uniformOrder_support _).mp hs))),zero_mul])]
  rw [ENNReal.toReal_sum (fun xs _=>ENNReal.mul_ne_top (G.uniformOrder.apply_ne_top xs) (by
    rw [PMF.toOuterMeasure_apply];exact (K xs).tsum_coe_indicator_ne_top A))]
  simp only [ENNReal.toReal_mul]
  rw [←UnknownLength.input_order_mean]
  apply sum_congr rfl;intro xs hs;congr 1
  have eq : G.records.card=xs.length:=by simpa using ((G.mem_orders xs).mp hs).length_eq.symm
  dsimp only [K];rw [eq];exact clock_pay _ _ _ _ _ _

def staticRun (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (table : Fin m → EdgeTicket k D) (ops : List (Op (Window k) (Record n)))
    (q : PMF (FullHistory n k cap b)) :=
  q.bind (fixedOps (tracedOp c ok) (ticketArrival c ok D) table (ops.map (keyOp id)))

private theorem fixed_append {A S J : Type} (b : J → S → PMF S) (v : J → S → A → PMF S) (t : Fin m → A)
    (a c : List (RandomOp J m)) (s : S) :
    fixedOps b v t (a++c) s=(fixedOps b v t a s).bind (fixedOps b v t c) := by
  induction a generalizing s with
  | nil=>simp [fixedOps,PMF.pure_bind]
  | cons op ops ih=>
    cases op <;> simp only [List.cons_append,fixedOps,PMF.bind_bind] <;> congr 1 <;> funext x <;> exact ih x

theorem static_append (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D) (a b : List (Op (Window k) (Record n)))
    (q : PMF (FullHistory n k cap _)) :
    staticRun c ok D id t (a++b) q=staticRun c ok D id t b (staticRun c ok D id t a q) := by
  simp only [staticRun,List.map_append,PMF.bind_bind]
  congr 1;funext s;exact fixed_append ..

def staticCell (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D) (j : Window k)
    (q : PMF (FullHistory n k cap b)) (xs : List (Record n)) :=
  staticRun c ok D id t (.boundary j::xs.map (.arrival (some j))) q

def staticTail (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D) (q : PMF (FullHistory n k cap b)) (xs : List (Record n)) :=
  staticRun c ok D id t (xs.map (.arrival none)) q

theorem static_clocked (c : CopyCode n k cap b) (ok : Frame n k cap b → Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D) (p : List (Window k × ℕ))
    (q : PMF (FullHistory n k cap b)) (xs : List (Record n)) :
    clocked (staticCell c ok D id t) (staticTail c ok D id t) p q xs=
      staticRun c ok D id t (blockTrace p xs) q := by
  induction p generalizing q xs with
  | nil=>rfl
  | cons z p ih=>
    obtain ⟨j,s⟩:=z
    rw [clocked,ih]
    exact (static_append c ok D id t (.boundary j::(xs.take s).map (.arrival (some j)))
      (blockTrace p (xs.drop s)) q).symm

/-- Even after fixing the entire physical table, each stage samples
independently marked original-label windows. The tested event can depend
on the table as well as on every physical replay or vote observation. -/
theorem clocks_given_tickets (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (ok : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n) (id : Edge n ↪ Fin m)
    (t : Fin m → EdgeTicket k (stageMax ss)) (A : Set (FullHistory n k cap b)) :
    ((G.uniformOrder.bind (fun xs=>(drawPlan G.records.card ss).bind
      (fun p=>staticRun c ok (stageMax ss) id t (blockTrace p xs) (tracedStart colors ok)))).toOuterMeasure A).toReal=
      markedRun (cellProcessor (staticCell c ok (stageMax ss) id t))
        (fun st tail=>((staticTail c ok (stageMax ss) id t st.2 tail).toOuterMeasure A).toReal)
        (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,tracedStart colors ok) G.records := by
  simp_rw [←static_clocked]
  exact arbitrary_clock_observable ..

end MatchingPTAS.CausalCall
