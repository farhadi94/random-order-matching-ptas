import MatchingPTAS.ResourceSerialPaidTransition

/-! A supported semantic state has a concrete register representative with
all original-label and fixed-grid invariants. The same representation
returned by the preceding serial transition can always be retained. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

private theorem boundary_subset {J} (pc : ClockPC J) :
    ∀j∈(afterOne pc).1,j∈pc.tail.map Prod.fst:=by
  have init (p : List (J×ℕ)) : ∀j∈(advance p).1,j∈p.map Prod.fst:=by
    induction p with
    | nil=>simp [advance]
    | cons z p ih=>
      obtain ⟨u,_|y⟩:=z
      · intro j h;rcases List.mem_cons.mp h with rfl|h;exact List.mem_cons_self;exact List.mem_cons_of_mem _ (ih j h)
      · simp [advance]
  rcases pc with ⟨_|⟨j,_|r⟩,tail⟩
  · simp [afterOne]
  · exact init tail
  · simp [afterOne]

theorem RegisterMachine.reached_condition (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (A H q N t : ℕ) (model : m.Model P A H) (fit : N<2^q) (ss : List (Window a.K×Request))
    (xs : List (Record n)) (source : ∀x∈xs,P x) (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (room : (xs.length+1)*A<2^w)
    (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ xs.length*A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
    let code:=a.code (cap:=cap) m.units
    let M:=fairCopy code (frameGuard m.guardWidth) colors ss N t
    ∀st∈(M.read M.start xs).support,
      (∃s,m.dec s=st.2 ∧ m.valid P A (xs.length*A) s) ∧
      ValidPC (fun y=>y.2<2^q) st.1 ∧ (afterOne st.1).1.length≤ss.length ∧
      ∀j∈(afterOne st.1).1,m.Command A (.boundary j):=by
  intro colors code M st hs
  let tree:=prefixTree code (frameGuard m.guardWidth) colors ss N xs
  have h0:=PMF.mem_support_map_iff Prod.snd (M.read M.start xs) st.2
  have payload : st.2∈(tree.fairLaw t).support:=by rw [show tree.fairLaw t=_ from prefix_tree_law ..];exact h0.mpr ⟨st,hs,rfl⟩
  rw [←actual_ticket_law t tree 0] at payload
  obtain ⟨bits,_,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp payload
  have projected:=m.prefix_payload P A H model N ss xs source bits commands room guards
  have valid:=m.actual_prefix P A H model N ss xs source bits commands room guards
  refine ⟨⟨_,projected.1.trans eq,valid.2.1⟩,?_⟩
  have previous:=fair_prefix_support code (frameGuard m.guardWidth) colors ss N t xs hs
  obtain ⟨_,plan,hp,hc⟩:=reached_rows (frameGuard m.guardWidth) code colors.law (drawPlan N ss) xs source st previous
  obtain ⟨order,total⟩:=drawnPlan_spec ss N plan hp
  have len : plan.length=ss.length:=by simpa using congrArg List.length order
  have all (u) (hu:u∈plan) : (u.2<2^q ∧ u.1∈ss.map Prod.fst):=by
    constructor
    · have le_sum (list : List ℕ) {s} (hs:s∈list):s≤list.sum:=by
        induction list with
        | nil=>simp at hs
        | cons z sh ih=>rcases List.mem_cons.mp hs with rfl|he;exact Nat.le_add_right ..;exact (ih he).trans (Nat.le_add_left ..)
      exact (le_sum _ (List.mem_map_of_mem (f:=Prod.snd) hu)).trans_lt (total.trans_lt fit)
    · rw [←order];exact List.mem_map_of_mem hu
  have bounds:=clock_bounds (fun u : Window a.K×ℕ=>u.2<2^q ∧ u.1∈ss.map Prod.fst)
    (fun _ _ _ h x=>⟨h.trans_lt x.1,x.2⟩) plan all xs.length
  rw [←hc] at bounds
  refine ⟨⟨fun _ h=>(bounds.1 _ h).1,fun _ h=>(bounds.2 _ h).1⟩,?_,?_⟩
  · have size := clockAt_budget plan xs.length;rw [←hc,len] at size
    have cons:=afterOne_budget st.1;omega
  · intro j hj
    obtain ⟨u,hu,eq⟩:=List.mem_map.mp (boundary_subset st.1 j hj)
    obtain ⟨r,hr,ok⟩:=List.mem_map.mp (bounds.1 u hu).2
    exact (ok.trans eq) ▸ commands r hr

end MatchingPTAS.Resources.Serial
