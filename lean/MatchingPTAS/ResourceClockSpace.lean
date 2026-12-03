import MatchingPTAS.ResourceActualQuotas
import MatchingPTAS.ResourceCodecs

/-! # Fixed bit layout of the live randomized clock for a public schedule -/
namespace MatchingPTAS.Resources
variable {J : Type} {w P : ℕ}

def boundedListCodec {A : Type*} {a : ℕ} (c : Codec A a) (P : ℕ) : Codec {xs : List A // xs.length≤P} ((a+1)*P) where
  put := fun v=>(c.opt.vec P).put (Vector.ofFn (fun i : Fin P=>v.val[i.val]?))
  inj := by
    intro x y h
    have eq := (c.opt.vec P).inj h
    apply Subtype.ext;apply List.ext_getElem?;intro j
    by_cases pos : j<P
    · simpa using congrArg (fun v : Vector (Option A) P=>v[j]) eq
    · have l := x.2;have r:=y.2
      rw [List.getElem?_eq_none (by omega : x.val.length ≤ j),List.getElem?_eq_none (by omega : y.val.length ≤ j)]

def commandCodec [DecidableEq J] (plan : List J) (h : plan.length≤2^w) : Codec {j : J // j∈plan} w where
  put := fun j=>⟨plan.idxOf j.val,(List.idxOf_lt_length_of_mem j.2).trans_le h⟩
  inj := by
    intro x y eq
    have same : plan.idxOf x.val=plan.idxOf y.val := congrArg Fin.val eq
    have hitX := List.getElem_idxOf (List.idxOf_lt_length_of_mem x.2)
    have hitY := List.getElem_idxOf (List.idxOf_lt_length_of_mem y.2)
    apply Subtype.ext
    simpa [←same,hitX] using hitY

def CompactPC (plan : List J) (P w : ℕ) :=
  let Item:={j : J // j∈plan}×Fin (2^w)
  Option Item × {xs : List Item // xs.length≤P}

def restorePC (plan : List J) (x : CompactPC plan P w) : ClockPC J :=
  let get := fun y : {j : J // j∈plan}×Fin (2^w)=>(y.1.1,y.2.val)
  ⟨x.1.map get,x.2.1.map get⟩

def pcCodec [DecidableEq J] (plan : List J) (h : plan.length≤2^w) (P : ℕ) :
    Codec (CompactPC plan P w) ((w+w+1)+(w+w+1)*P) :=
  let item := (commandCodec plan h).pair (wordCodec w)
  item.opt.pair (boundedListCodec item P)

def ValidPC (Q : J×ℕ→Prop) (pc : ClockPC J) := (∀x∈pc.tail,Q x) ∧ (∀x∈pc.current,Q x)

theorem valid_advance (Q : J×ℕ→Prop) (down : ∀j u v,u≤v→Q (j,v)→Q (j,u)) (p : List (J×ℕ))
    (ok : ∀x∈p,Q x) : ValidPC Q (advance p).2 := by
  induction p with
  | nil=>simp [ValidPC,advance]
  | cons x p ih=>
    obtain ⟨j,k⟩ := x
    have rest := fun x hx=>ok x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero => exact ih rest
    | succ k=>simpa [ValidPC,advance] using And.intro rest (down j k (k+1) (Nat.le_succ _) (ok _ List.mem_cons_self))

theorem valid_afterOne (Q : J×ℕ→Prop) (down : ∀j u v,u≤v→Q (j,v)→Q (j,u)) (s : ClockPC J)
    (ok : ValidPC Q s) : ValidPC Q (afterOne s).2 := by
  obtain ⟨_|⟨j,_|k⟩,tail⟩:=s
  · exact ok
  · exact valid_advance Q down _ ok.1
  · exact ⟨ok.1,by simpa [afterOne] using down j k (k+1) (Nat.le_succ _) (ok.2 _ (by simp))⟩

theorem clock_bounds (Q : J×ℕ→Prop) (down : ∀j u v,u≤v→Q (j,v)→Q (j,u)) (p : List (J×ℕ))
    (ok : ∀x∈p,Q x) (i : ℕ) : ValidPC Q (clockAt p i) := by
  induction i with
  | zero=>exact valid_advance Q down p ok
  | succ i ih=>exact valid_afterOne Q down _ ih

theorem compactClock (cmds : List J) (pc : ClockPC J)
    (len : pc.tail.length≤P) (safe : ValidPC (fun pair=>pair.1∈cmds ∧ pair.2<2^w) pc) :
    ∃s : CompactPC cmds P w,restorePC cmds s=pc := by
  let edge (x : J×ℕ) (h : x.1∈cmds ∧ x.2<2^w) : {j : J // j∈cmds}×Fin (2^w) := (⟨x.1,h.1⟩,⟨x.2,h.2⟩)
  let tail := List.ofFn (fun i : Fin pc.tail.length=>edge (pc.tail.get i) (safe.1 _ (List.get_mem _ i)))
  let cur := pc.current.pbind (fun x h=>some (edge x (safe.2 x h)))
  refine ⟨⟨cur,⟨tail,by simpa [tail] using len⟩⟩,?_⟩
  have ts : tail.map (fun y=>(y.1.val,y.2.val))=pc.tail := by simp [tail,edge,List.map_ofFn,Function.comp_def]
  cases pc with
  | mk current more=>
    cases current with
    | none=>simp [restorePC,cur,ts]
    | some x=>simp [restorePC,cur,edge,ts]

private theorem le_total {a : ℕ} {xs : List ℕ} (h : a∈xs) : a≤xs.sum := by
  induction xs with
  | nil=>simp at h
  | cons e xs ih=>obtain rfl|ok:=List.mem_cons.mp h <;> simp;exact (ih ok).trans (Nat.le_add_left ..)

theorem clock_layout (program : List (J×Request)) (N : ℕ) (physical : List (J×ℕ))
    (support : physical∈(drawPlan N program).support) (i : ℕ) (num : N<2^w) :
    ∃s : CompactPC (program.map Prod.fst) program.length w,restorePC _ s=clockAt physical i := by
  obtain ⟨cmd,count⟩ := drawnPlan_spec program N physical support
  have size : physical.length=program.length := by simpa using congrArg List.length cmd
  apply compactClock _ _ ((clockAt_budget physical i).trans_eq size)
  apply clock_bounds _ (fun _ _ _ ule hold=>⟨hold.1,ule.trans_lt hold.2⟩)
  intro x hx
  refine ⟨cmd ▸ List.mem_map_of_mem hx,?_⟩
  exact (le_total (List.mem_map_of_mem (f:=Prod.snd) hx)).trans_lt (count.trans_lt num)

end MatchingPTAS.Resources
