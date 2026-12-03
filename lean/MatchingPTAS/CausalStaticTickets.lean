import MatchingPTAS.CausalCallVotes
import MatchingPTAS.CausalCallCalibration

/-! Immutable acceptance bits indexed by original label, slot, and possible
departure time, sampled before any scores or clocks are exposed. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration
open scoped Classical
variable {n k : ℕ}

def independentFields {α : Type} : {m : ℕ} → (Fin m → PMF α) → PMF (Fin m → α)
  | 0,_=>PMF.pure Fin.elim0
  | m+1,p=>(p 0).bind fun x=>(independentFields (fun i : Fin m=>p i.succ)).map (Fin.cons x)

theorem field_eval {α : Type} {m : ℕ} (p : Fin m → PMF α) (i : Fin m) :
    (independentFields p).map (fun t=>t i)=p i := by
  induction m with
  | zero=>exact Fin.elim0 i
  | succ m ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [independentFields,PMF.map_bind,PMF.map_comp,Function.comp_def,Fin.cons_zero]
      change ((p 0).bind fun x=>((independentFields (fun j : Fin m=>p j.succ)).bind fun _=>PMF.pure x))=_
      simp [PMF.bind_const,PMF.bind_pure]
    · simp only [independentFields,PMF.map_bind,PMF.map_comp,Function.comp_def,Fin.cons_succ,ih,PMF.bind_const]

theorem fields_map {α β : Type} {m : ℕ} (p : Fin m → PMF α) (f : Fin m → α → β) :
    (independentFields p).map (fun z i=>f i (z i))=independentFields (fun i=>(p i).map (f i)) := by
  induction m with
  | zero=>
    rw [independentFields,independentFields,PMF.pure_map]
    congr 1;funext i;exact Fin.elim0 i
  | succ m ih=>
    let pp:=fun j : Fin m=>p j.succ
    let ff:=fun j : Fin m=>f j.succ
    simp only [independentFields,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.bind_map]
    congr 1;funext x
    rw [←ih pp ff,PMF.map_comp]
    congr 1;funext z i
    exact Fin.cases rfl (fun _=>rfl) i

theorem fields_atom {α β : Type} [Fintype α] {m : ℕ} (p : Fin m → PMF α) (f : (Fin m → α) → β) (out : β) :
    (((independentFields p).map f) out).toReal=productMean p (fun z=>if f z=out then 1 else 0) := by
  induction m with
  | zero=>
    rw [independentFields,PMF.pure_map]
    by_cases h : f Fin.elim0=out
    · simp [h,PMF.pure_apply,productMean]
    · simp [h,Ne.symm h,PMF.pure_apply,productMean]
  | succ m ih=>
    rw [independentFields,PMF.map_bind,PMF.bind_apply,tsum_fintype,
      ENNReal.toReal_sum (fun a _=>ENNReal.mul_ne_top ((p 0).apply_ne_top _) (PMF.apply_ne_top _ _))]
    unfold productMean oneMean
    apply sum_congr rfl;intro a _
    rw [ENNReal.toReal_mul,PMF.map_comp,ih]
    rfl

/-- There is a separate slot coordinate for its terminal probability 1.
Each of the others has the preassigned rational rate of a single stage. -/
def stageRate (rate : ℕ → ℚ) {D : ℕ} (i : Fin (D+2)) := if i.val=0 then (1:ℚ) else min 1 (rate (i.val-1))

def indexRule {n : ℕ} (D : ℕ) (f : Departure n) (e : Edge n) : Fin (D+2) :=
  let a:=f.stamp[e.lo.val]
  let b:=f.stamp[e.hi.val]
  if f.stages≤a ∧ f.stages≤b then 0 else
    ⟨min D (min f.stages (min a b+1))+1,by have h:=min_le_left D (min f.stages (min a b+1));omega⟩

theorem picked_rate (rate : ℕ → ℚ) (D : ℕ) (f : Departure n) (e : Edge n) (bound : f.stages≤D) :
    stageRate rate (indexRule D f e)=suffixChance rate f e := by
  let a:=f.stamp[e.lo.val]
  let b:=f.stamp[e.hi.val]
  have le : min f.stages (min a b+1)≤D:=(min_le_left ..).trans bound
  dsimp only [a,b] at le
  by_cases yes : f.stages≤f.stamp[e.lo.val] ∧ f.stages≤f.stamp[e.hi.val] <;> simp [indexRule,suffixChance,stageRate,yes,min_eq_right le]

def fieldsFor (D : ℕ) (rates : Fin k → ℕ → ℚ) :=
  independentFields (fun j=>independentFields (fun i : Fin (D+2)=>Resources.coin (stageRate (rates j) i)))

def takeField (D : ℕ) (rules : Vector (Option (Departure n)) k) (x : Record n) (j : Fin k)
    (t : Fin (D+2) → Bool) : Bool :=
  match rules[j.val] with | none=>false | some f=>t (indexRule D f x.edge)

theorem tickets_for_slot (D : ℕ) (rates : Fin k → ℕ → ℚ) (rules : Vector (Option (Departure n)) k)
    (x : Record n) (j : Fin k) (bounded : ∀f,rules[j.val]=some f → f.stages≤D) :
    (independentFields (fun i : Fin (D+2)=>Resources.coin (stageRate (rates j) i))).map (takeField D rules x j)=
      ticketLaw rates rules x j := by
  cases h : rules[j.val] with
  | none=>
    rw [show takeField D rules x j=fun _=>false from funext (fun _=>by simp [takeField,h])]
    simp only [ticketLaw,h]
    apply PMF.bind_const
  | some f=>
    rw [show takeField D rules x j=fun t=>t (indexRule D f x.edge) from funext (fun _=>by simp [takeField,h])]
    simp only [ticketLaw,h]
    rw [field_eval,picked_rate _ _ _ _ (bounded _ h)]

/-- Conditioning on old independent columns can reveal the prospective
old graph on all original labels. A new rule still reads an untouched
column. All rates and field laws below are independent of the input,
the adaptive departure stamps, and every original-label clock. -/
theorem immutable_record_vote (D : ℕ) (permit : Fin k → Vector Bool k → Record n → Bool)
    (rates : Fin k → ℕ → ℚ) (rules : Vector (Option (Departure n)) k) (x : Record n)
    (bounded : ∀j : Fin k,∀f,rules[j.val]=some f → f.stages≤D) :
    (fieldsFor D rates).map (fun table=>voteBits permit rules x (fun j=>takeField D rules x j (table j)))=
      voteSet permit rates rules x := by
  let f:=fun (table : Fin k → Fin (D+2) → Bool) (j : Fin k)=>takeField D rules x j (table j)
  change (fieldsFor D rates).map (voteBits permit rules x ∘ f)=_
  rw [←PMF.map_comp]
  have selected : (fieldsFor D rates).map f=independentFields (ticketLaw rates rules x) := by
    unfold fieldsFor f
    rw [fields_map]
    congr 1;funext j;exact tickets_for_slot _ _ _ _ j (bounded j)
  rw [selected]
  apply PMF.ext;intro v
  rw [←ENNReal.ofReal_toReal (PMF.apply_ne_top _ v),←ENNReal.ofReal_toReal (PMF.apply_ne_top (voteSet permit rates rules x) v)]
  congr 1
  rw [fields_atom,operational_votes]
  congr 1;funext t;by_cases eq : voteBits permit rules x t=v <;> simp [eq]

end MatchingPTAS.CausalCall
