import MatchingPTAS.CausalProgramFaults
import MatchingPTAS.CausalJournalCounts
import MatchingPTAS.CausalMarkerSchedule
import MatchingPTAS.CausalTunedClock
import MatchingPTAS.SamplingCapacityPast
import MatchingPTAS.SamplingCapacityLimits

noncomputable section
namespace MatchingPTAS.CausalCall
open Concentration Resources UnknownLength OuterCut PriceRound Acquisition CausalCommandPlan
open scoped Classical
variable {W I O n k : ℕ} {τ : ℚ}

theorem boundary_control {ops : List (Op (Window k) (Record n))} {w : Window k} :
    w∈ops.filterMap controlOf ↔ .boundary w∈ops := by
  constructor
  · intro h;obtain ⟨u,hu,eq⟩:=List.mem_filterMap.mp h
    cases u with
    | arrival _ _=>contradiction
    | boundary v=>have e:v=w:=Option.some.inj eq;exact e ▸ hu
  · intro h;exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

private theorem first_occurrence {A : Type} (x : A) (xs : List A) (yes : x∈xs) :
    ∃a b,xs=a++x::b ∧ x∉a := by
  induction xs with
  | nil=>contradiction
  | cons y xs ih=>
    by_cases same:y=x
    · subst y;exact ⟨[],xs,rfl,List.not_mem_nil⟩
    · obtain ⟨a,b,eq,no⟩:=ih ((List.mem_cons.mp yes).resolve_left (Ne.symm same))
      exact ⟨y::a,b,congrArg (y::·) eq,by simp [Ne.symm same,no]⟩

private theorem first_cut {A B : Type} (f : A→Option B) (g : B) (a b xs ys : List A) (x y : A)
    (same : a++x::xs=b++y::ys) (left : ∀v∈a,f v≠some g) (right : ∀v∈b,f v≠some g)
    (hx:f x=some g) (hy:f y=some g) : a=b ∧ x=y := by
  let test:=fun z=>decide (f z≠some g)
  have lx : ∀z∈a,test z=true:=fun z hz=>decide_eq_true (left z hz)
  have ly : ∀z∈b,test z=true:=fun z hz=>decide_eq_true (right z hz)
  have t:=congrArg (List.takeWhile test) same
  have nx : ¬test x:=by simp [test,hx]
  have ny : ¬test y:=by simp [test,hy]
  have e:a=b:=by
    rw [List.takeWhile_append_of_pos lx,List.takeWhile_append_of_pos ly,List.takeWhile_cons_of_neg nx,List.takeWhile_cons_of_neg ny,List.append_nil,List.append_nil] at t
    exact t
  subst b
  exact ⟨rfl,List.cons.inj ((List.append_right_inj a).mp same) |>.1⟩

theorem ProgramRecipe.window_projection (a : ProgramRecipe O I W τ) :
    a.schedule.map Prod.fst=windows I (priceSlots W τ) (fun j=>(a.spec j).stages):=program_projection ..

theorem TuningInput.freeze_info (t : TuningInput W τ) (I n cap : ℕ) (unit : Record n→ℕ) :
    let a:=t.program I n scoreDen
    let c:=a.code (cap:=cap) unit
    ∀(ops pre rest : List (Op (Window a.K) (Record n))) (g : Fin a.K) (N : ℕ),
    (ops.filterMap controlOf).IsPrefix (a.schedule.map Prod.fst) →
    ops=pre++(.boundary (.freeze g N)::rest) →
    (∀x∈pre,noLaterActivation c g.val x) ∧
    (∃left right,pre=left++(.boundary (.mark g)::right) ∧ .boundary (.mark g)∉left ∧ .boundary (.freeze g N)∉right) ∧
    ∀j : Fin a.K,c.group j=g→∃(o:Fin (outerRounds t.gain))(i:Fin I)(p:Test W (τ:ℝ)),
      j=assigned o i.val I (priceID p) ∧ N=(t.innerAt I o i).design.stages n := by
  intro a c ops pre rest g N proj splitOps
  obtain ⟨more,hmore⟩:=proj
  let L:=pre.filterMap controlOf
  let R:=rest.filterMap controlOf++more
  have cal : a.schedule.map Prod.fst=L++(.freeze g N::R):=by
    simpa only [splitOps,List.filterMap_append,List.filterMap_cons,controlOf,List.append_assoc,List.cons_append,L,R] using hmore.symm
  have chron:=chronological_prefix I (priceSlots W τ) (fun j=>(a.spec j).stages) L [] R g N (by rw [←a.window_projection];exact cal)
  have prior (w) (hw:w∈L) : freezer w≠some g:=fun e=>lt_irrefl _ (chron g (List.mem_filterMap.mpr ⟨w,hw,e⟩))
  have member : g∈(List.finRange a.K).filter (isTraining I (priceSlots W τ)) := by
    rw [←freeze_schedule I (priceSlots W τ) (fun j=>(a.spec j).stages),←a.window_projection,cal]
    exact List.mem_filterMap.mpr ⟨.freeze g N,by simp,rfl⟩
  have active : g.val%(priceSlots W τ)=0 ∧ (g.val/(priceSlots W τ))%(I+1)≠0:=of_decide_eq_true (List.mem_filter.mp member).2
  have pos : 0<priceSlots W τ:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have self : c.group g=g:=by
    apply Fin.ext;change g.val/(priceSlots W τ)*(priceSlots W τ)=g.val
    have e:=Nat.mod_add_div g.val (priceSlots W τ);rw [active.1,Nat.zero_add,Nat.mul_comm] at e;exact e
  have before (x) (hx:x∈pre) : noLaterActivation c g.val x:=by
    cases x with
    | arrival _ _=>trivial
    | boundary w=>
      intro u hu eq
      have low:=chron (c.group u) (List.mem_filterMap.mpr ⟨w,boundary_control.mpr hx,eq⟩)
      have monotone : (c.group g).val≤(c.group u).val:=Nat.mul_le_mul_right _ (Nat.div_le_div_right hu)
      exact (not_lt_of_ge (self ▸ monotone)) low
  have identity (j : Fin a.K) (group:c.group j=g) :
      ∃(o:Fin (outerRounds t.gain))(i:Fin I)(p:Test W (τ:ℝ)),j=assigned o i.val I (priceID p) := by
    obtain ⟨o,s,p,eq⟩ : ∃(o:Fin (outerRounds t.gain))(s:Fin (I+1))(p:Test W (τ:ℝ)),j=slotID o s (priceID p):=
      ⟨_,_,_,(slot_reassemble j).symm⟩
    induction s using Fin.cases with
    | zero=>
      rw [eq] at group
      have owner:=chronological_groups pos o (0:Fin (I+1)) (priceID p)
      change startSlot _ _=g at group
      have no:=active.2
      rw [←group,owner] at no
      simp [groupID,slotID,epoch,Nat.mul_div_left _ pos] at no
    | succ i=>exact ⟨o,i,p,eq.trans (ProgramRecipe.assigned_eq o i p).symm⟩
  have decode (j : Fin a.K) (group:c.group j=g) :
      ∃(o:Fin (outerRounds t.gain))(i:Fin I)(p:Test W (τ:ℝ)),j=assigned o i.val I (priceID p) ∧
        N=(t.innerAt I o i).design.stages n ∧ .mark g∈L := by
    obtain ⟨o,i,p,eq⟩:=identity j group
    let Y:=t.innerAt I o i
    let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    let A:=(a.initialPart g).map Prod.fst++(trainRequests g Y.rate den (Y.design.stages n)).map Prod.fst
    have cg:= (tuned_clock t I n cap o i p unit).2.1
    rw [←eq,group] at cg
    have cut : a.schedule.map Prod.fst=A++(.freeze g (Y.design.stages n)::(a.finalPart g).map Prod.fst):=by
      rw [cg];simp [A,den,Y,a,List.append_assoc]
    have off (w) (mem:w∈A) : freezer w≠some g:=by
      rcases List.mem_append.mp mem with early|localW
      · intro e
        have low:=a.earlier_owner g w early
        cases w <;> simp_all [freezer,groupOfWindow]
      · rw [train_cold _ _ _ _ w localW];simp
    have matchCut:=first_cut freezer g L A R _ (.freeze g N) (.freeze g (Y.design.stages n)) (cal.symm.trans cut) prior off rfl rfl
    exact ⟨o,i,p,eq,Window.freeze.inj matchCut.2 |>.2,by rw [matchCut.1];simp [A,trainRequests]⟩
  refine ⟨before,?_,?_⟩
  · obtain ⟨_,_,_,_,_,mark⟩:=decode g self
    obtain ⟨left,right,spl,first⟩:=first_occurrence (Op.boundary (.mark g)) pre (boundary_control.mp mark)
    exact ⟨left,right,spl,first,fun seen=>prior (.freeze g N) (boundary_control.mpr (spl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ seen))) rfl⟩
  · intro j hj;obtain ⟨o,i,p,e,f,_⟩:=decode j hj;exact ⟨o,i,p,e,f⟩

end MatchingPTAS.CausalCall
