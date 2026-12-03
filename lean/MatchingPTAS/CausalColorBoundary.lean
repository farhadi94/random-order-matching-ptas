import MatchingPTAS.CausalColorOrder
import MatchingPTAS.CausalColorPast

/-! At the start of an outer round the actual past can be generated using
only the earlier outer color blocks. Revealing the next block recolors the
journal without changing its observations or the unordered unread set. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b m O I W : ℕ} {τ : ℚ}

theorem on_prefix_tape (id : Edge n ↪ Fin m) (ss : List (Window k×Request))
    (U : Finset (Record n)) (a) (ha : a∈(prefixTape id ss U).support) :
    ∀op∈a.1,∃w∈ss.map Prod.fst,op=.boundary w ∨ ∃x,op=.arrival (some w) x := by
  induction ss generalizing U a with
  | nil=>simp [prefixTape] at ha;subst a;simp
  | cons z ss ih=>
    rcases z with ⟨w,q⟩
    obtain ⟨_,_,ord⟩:=(PMF.mem_support_bind_iff _ _ _).mp ha
    obtain ⟨xs,_,run⟩:=(PMF.mem_support_bind_iff _ _ _).mp ord
    obtain ⟨a,has,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp run
    intro op mem
    rcases List.mem_append.mp mem with first | rest
    · refine ⟨w,List.mem_cons_self,?_⟩
      rcases List.mem_cons.mp first with rfl|arrival
      · exact Or.inl rfl
      · obtain ⟨x,_,rfl⟩:=List.mem_map.mp arrival;exact Or.inr ⟨x,rfl⟩
    · obtain ⟨v,seen,shape⟩:=ih _ _ has op rest
      exact ⟨v,List.mem_cons_of_mem _ seen,shape⟩

def ProgramRecipe.colorsBefore (a : ProgramRecipe O I W τ) (o : Fin O) (ss : List (Window a.K×Request)) :=
  ∀w∈ss.map Prod.fst,(groupOfWindow w).val<o.val*(I+1)*priceSlots W τ ∨
    w=.mark (ProgramRecipe.first o (0:Fin (I+1)))

theorem ProgramRecipe.color_boundary (a : ProgramRecipe O I W τ) (o : Fin O) (ss : List (Window a.K×Request))
    (calendar : a.colorsBefore o ss) (D : ℕ) (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket a.K D)
    (old more : List (ColorBlock n)) (count : old.length=o.val) (unit : Record n→ℕ)
    (U : Finset (Record n)) (h : FullHistory n a.K cap a.B) :
    let χ:=packColorRows a.seedTime old
    let ψ:=packColorRows a.seedTime (old++more)
    let op:=fun w s xs=>staticCell (a.code unit) shapeGuard D id tab w (PMF.pure s) xs
    fixedColor χ h → blank (o.val*(I+1)*priceSlots W τ) h →
    (stateBefore (fun (x : Record n)=>id x.edge) op ss h U).map (fun v=>(historyColors ψ v.1,v.2))=
      stateBefore (fun (x : Record n)=>id x.edge) op ss (historyColors ψ h) U := by
  intro χ ψ op fixed blanked
  let c:=a.code (cap:=cap) unit
  let d:=priceSlots W τ
  let cut:=o.val*(I+1)*d
  have dpos : 0<d:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have agree (j : Fin a.K) (early : j.val<cut) : a.colorMatch χ ψ (coords j).1 :=
    a.pack_prior old more _ (count ▸ slot_before_outer j o early)
  have group (j : Fin a.K) (early : (c.group j).val<cut) : j.val<cut :=
    grouped_before_outer d dpos j (o.val*(I+1)) early
  have cold (w) (hw : w∈ss.map Prod.fst) (j : Fin a.K) (late : cut≤j.val) :
      freezer w≠some (c.group j) := by
    rcases calendar w hw with past|rfl
    · intro eq
      have owner : groupOfWindow w=c.group j := by cases w <;> simp_all [freezer,groupOfWindow]
      exact (not_lt_of_ge late) (group j (owner ▸ past))
    · simp [freezer]
  have access (w) (hw : w∈ss.map Prod.fst) : colorRead c χ ψ (.boundary w) ∧
      ∀x,colorRead c χ ψ (.arrival (some w) x) := by
    rcases calendar w hw with past|rfl
    · cases w with
      | mark | reference | close | freeze=>exact ⟨fun _ _=>trivial,fun _ _ _=>trivial⟩
      | candidates g i=>
        have prior (j : Fin a.K) (eq : c.group j=g) := agree j (group j (eq.symm ▸ past))
        exact ⟨fun f eq j active=>eq ▸ a.score_colors unit j χ ψ (prior j active) _ _ i,
          fun x f eq j active bits=>by rw [eq,a.candidate_colors (cap:=cap) unit j χ ψ (prior j active)]⟩
      | degrees g i=>
        exact ⟨fun _ _=>trivial,fun x f eq j active bits=>by
          rw [eq,a.candidate_colors (cap:=cap) unit j χ ψ (agree j (group j (active.symm ▸ past)))]⟩
    · exact ⟨fun _ _=>trivial,fun _ _ _=>trivial⟩
  rw [prefix_ops_fixed,prefix_ops_fixed,PMF.map_bind]
  rw [←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind]
  congr 1;funext z yes
  have uses (u) (seen : u∈z.1) : colorRead c χ ψ u := by
    obtain ⟨w,hw,rfl|⟨x,rfl⟩⟩:=on_prefix_tape id ss U z yes u seen
    · exact (access w hw).1
    · exact (access w hw).2 x
  have eq:=repainted_prefix c D cut id tab χ ψ (a.causal_candidates unit χ)
    (fun j early=>a.candidate_colors unit j χ ψ (agree j early)) z.1
    (tape_off c cut id ss cold U z yes) uses h fixed blanked
  simp only [staticRun,PMF.pure_bind,PMF.map_comp]
  change ((ticketOps c shapeGuard D id tab z.1 h).map (fun y=>(historyColors ψ y,z.2)))=_
  exact (PMF.map_comp (historyColors ψ) _ (fun h=>(h,z.2))).symm.trans
    (congrArg (PMF.map (fun h=>(h,z.2))) eq)

end MatchingPTAS.CausalCall
