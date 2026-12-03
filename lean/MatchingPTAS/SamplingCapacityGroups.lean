import MatchingPTAS.SamplingCapacityPrefix

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength OuterCut PriceRound Acquisition Finset PrefixOrders Concentration
open scoped Classical
variable {W m D : ℕ} {τ : ℚ}

theorem TuningInput.clean_entry (t : TuningInput W τ) (I n r : ℕ) (small:r≤n) (o : Fin (outerRounds t.gain)) (s : Fin (I+1))
    (G : GraphInput n) (unit : Record n→ℕ) (id : Edge n↪Fin m) (w : Edge n→ℕ) :
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let c:=a.code (cap:=cap) unit
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o s
    ∀(z : Master n a.K cap a.B m D) (init : FullHistory n a.K cap a.B) (entry : Position n a.K cap a.B)
    (colors : PMF (Vector (Finset (Fin n)) a.B)),
    init∈(tracedStart colors shapeGuard).support →
    entry∈(physicalRequests c shapeGuard D id z.1 (a.initialPart g) (init,G.records)).support →
    (∃es,z.2.reverseEvents.reverse=entry.1.reverseEvents.reverse++es) →
    (∀j:Fin a.K,j.val<g.val→z∉t.priceFault I n cap m D G id w unit r j) →
    ∃f,entry.1.current=some f ∧ (fixedReference c D g.val f id z.1 entry.2).card≤t.innerFactor I o (s.val-1)*r := by
  intro a cap c g z init entry colors start can path good
  have prog : (a.initialPart g).IsPrefix a.schedule:=by
    unfold ProgramRecipe.initialPart ProgramRecipe.schedule CausalCommandPlan.program
    let grp:=CausalCommandPlan.commandGroup I (priceSlots W τ) (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)
    refine ⟨((List.finRange a.K).drop g.val).flatMap grp,?_⟩
    rw [←List.flatMap_append,List.take_append_drop]
  have early (h N) (mem:Window.freeze h N∈(a.initialPart g).map Prod.fst) (j:Fin a.K) (own:c.group j=h): j.val<g.val:=by
    have bound:=a.earlier_owner g _ mem
    change h.val<g.val at bound
    have pos : 0<priceSlots W τ:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have e : g.val=epoch o s*(priceSlots W τ):=by simp [g,ProgramRecipe.first,groupID,slotID]
    rw [←own,e] at bound
    change j.val/(priceSlots W τ)*(priceSlots W τ)<_ at bound
    rw [e]
    exact (Nat.div_lt_iff_lt_mul pos).mp ((Nat.mul_lt_mul_right pos).mp bound)
  obtain ⟨f,hf,storage⟩:=t.certified_request I n r small G unit id w z init entry colors (a.initialPart g) g.val start
    (prog.map _) early good path can
  refine ⟨f,hf,?_⟩
  let v:=promisedVotes c f D id z.1
  have origins:=storage.bank.slot_input v
  have size:=t.remaining_sparse I n r cap f.boxes v entry.2 G o s origins
    (fun u p _=>Nat.eq_zero_of_le_zero (by simpa only [t.limit_at,Fin.val_zero,if_true] using storage.sizes (slotID u (0:Fin (I+1)) p)))
    (fun u i p _=>by have bound:=storage.sizes (slotID u i.succ p);rw [t.limit_at] at bound;simpa using bound)
  change (edgeSet (tagged f.boxes v g.val entry.2)).card≤_
  exact card_image_le.trans (by simpa only [g,ProgramRecipe.first,groupID,slotID,Fin.val_mk,Nat.add_zero] using size)

theorem TuningInput.price_entry_size (t : TuningInput W τ) (I n r : ℕ) (small:r≤n) (o : Fin (outerRounds t.gain))
    (i:Fin I) (p:Test W (τ:ℝ)) (G : GraphInput n) (unit : Record n→ℕ) (id : Edge n↪Fin m) (w : Edge n→ℕ) :
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let c:=a.code (cap:=cap) unit
    let j:=assigned o i.val I (priceID p)
    let g:=c.group j
    let Y:=t.innerAt I o i
    let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    ∀(z : Master n a.K cap a.B m D) (colors : PMF (Vector (Finset (Fin n)) a.B))
    (v : GroupVisit G c colors shapeGuard id (a.initialPart g) (a.finalPart g) g Y.rate den (Y.design.stages n) z)
    (f),v.start.1.current=some f →
    (∀l:Fin a.K,l<j→z∉t.priceFault I n cap m D G id w unit r l) →
    ((fixedReference c D g.val f id z.1 v.start.2).card:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*r := by
  intro a cap c j g Y den z colors v f entry good
  obtain ⟨tr⟩:=requests_interval G c shapeGuard id z.1 _ _ _ v.training
  obtain ⟨fr⟩:=requests_interval G c shapeGuard id z.1 _ _ _ v.freeze
  obtain ⟨tail,eq⟩:=(journal_eof G c shapeGuard id z.1 _ _ z v.finish).2
  have path : ∃es,z.2.reverseEvents.reverse=v.start.1.reverseEvents.reverse++es:=⟨_,by rw [eq,fr.journal,tr.journal,List.append_assoc,List.append_assoc]⟩
  have gr : g=ProgramRecipe.first o i.succ:=(tuned_clock t I n cap o i p unit).1
  have low : g.val≤j.val:=Nat.div_mul_le_self _ _
  obtain ⟨f',ef,hf⟩:=t.clean_entry I n r small o i.succ G unit id w z v.initial v.start colors v.init (gr ▸ v.previous) path
    (fun l hl=>good l (lt_of_lt_of_le (gr ▸ hl) low))
  rw [entry] at ef;cases ef
  rw (occs:=.pos [1]) [congrArg Fin.val gr]
  have bound : (fixedReference c D (ProgramRecipe.first (W:=W) (τ:=τ) o i.succ).val f id z.1 v.start.2).card≤t.innerFactor I o i*r:=by simpa using hf
  exact_mod_cast bound.trans (Nat.mul_le_mul_right r (Nat.le_succ _))

end MatchingPTAS.CausalCall
