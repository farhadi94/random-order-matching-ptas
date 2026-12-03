import MatchingPTAS.WeightSparseBank
import Mathlib.Data.List.NodupEquivFin

/-! Finite families of independent children may be updated in the
physical order of the key array. This avoids storing any auxiliary
enumeration of states and preserves the complete joint law. -/
noncomputable section
namespace MatchingPTAS.WeightSparseBank
open Finset UnknownLength
open scoped Classical ENNReal

private theorem map_inj_atom {α β : Type} (p : PMF α) (f : α→β) (inj : Function.Injective f) (x : α) :
    p.map f (f x)=p x:=by
  rw [PMF.map_apply,tsum_eq_single x]
  · simp
  · intro y ne
    have diff : f x≠f y:=fun eq=>ne (inj eq.symm)
    simp [diff]

theorem family_atom {j : ℕ} {α : Type} (p : Fin j→PMF α) (x : Fin j→α) :
    drawFamily (fun _=>α) p x=∏i,p i (x i) := by
  induction j with
  | zero=>
    have eq : x=Fin.elim0:=funext (fun j=>j.elim0)
    simp [drawFamily,eq]
  | succ j ih=>
    let tail:=fun i : Fin j=>x i.succ
    have inj (z : α) : Function.Injective (Fin.cons (α:=fun _ : Fin (j+1)=>α) z):=by
      intro u v eq;funext i;simpa using congrFun eq i.succ
    have val : Fin.cons (x 0) tail=x:=Fin.cons_self_tail x
    rw [drawFamily,PMF.bind_apply,tsum_eq_single (x 0),Fin.prod_univ_succ]
    · let μ:=drawFamily (fun _ : Fin j=>α) (fun i=>p i.succ)
      have single : (μ.map (Fin.cons (α:=fun _:Fin (j+1)=>α) (x 0))) x=μ tail:=by
        calc
          _ = (μ.map (Fin.cons (α:=fun _:Fin (j+1)=>α) (x 0))) (Fin.cons (x 0) tail):=congrArg _ val.symm
          _ = μ tail:=map_inj_atom μ _ (inj _) tail
      rw [single,show μ tail=_ from ih (fun i=>p i.succ) tail]

    · intro z ne
      have absent : x∉((drawFamily (fun _ : Fin j=>α) (fun i=>p i.succ)).map (Fin.cons z)).support:=by
        intro h
        obtain ⟨u,_,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp h
        exact ne (by simpa using congrFun eq 0)
      apply mul_eq_zero_of_right
      apply (PMF.apply_eq_zero_iff _ x).mpr absent

def drawByIndex {κ σ : Type} {m : ℕ} (S : Finset κ) (e : S≃Fin m) (p : S→PMF σ) : PMF (S→σ) :=
  (drawFamily (fun _ : Fin m=>σ) (fun i=>p (e.symm i))).map (fun t s=>t (e s))

theorem indexed_atom {κ σ : Type} {m : ℕ} (S : Finset κ) (e : S≃Fin m) (p : S→PMF σ) (out : S→σ) :
    drawByIndex S e p out=∏s,p s (out s) := by
  let f:=fun (v:Fin m→σ) (s:S)=>v (e s)
  have inj : Function.Injective f:=by intro u v eq;funext i;simpa [f] using congrFun eq (e.symm i)
  let x:=fun i=>out (e.symm i)
  have eq : f x=out:=by funext s;simp [f,x]
  change (drawFamily _ _).map f out=_
  rw [←eq,map_inj_atom _ _ inj,family_atom]
  simpa [x,f] using e.symm.prod_comp (fun s=>p s (out s))

theorem draw_physical_order {κ σ : Type} [DecidableEq κ] (ls : List κ) (nodup : ls.Nodup)
    (p : ls.toFinset→PMF σ) :
    let e : ls.toFinset≃Fin ls.length:=
      (Equiv.subtypeEquivRight (fun _=>List.mem_toFinset)).trans (List.Nodup.getEquiv ls nodup).symm
    drawByIndex ls.toFinset e p=drawOn ls.toFinset p := by
  intro e
  ext x
  exact (indexed_atom _ e p x).trans (indexed_atom _ (Fintype.equivFin _) p x).symm

end MatchingPTAS.WeightSparseBank
