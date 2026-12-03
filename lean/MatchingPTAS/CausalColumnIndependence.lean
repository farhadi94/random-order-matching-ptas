import MatchingPTAS.CausalDeferredRows
import MatchingPTAS.SamplingPatternTail

/-! The immutable label-major private table can equally be generated in
slot order. All old columns may be revealed before drawing any new ones. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Concentration Resources
open scoped Classical
variable {A : Type} {m k : ℕ}

theorem fields_mass [Fintype A] (p : Fin m → PMF A) (z : Fin m → A) :
    (independentFields p z).toReal=∏i,(p i (z i)).toReal := by
  have h:=fields_atom p id z
  rw [PMF.map_id,productMean_explicit] at h
  simpa [id_eq,mul_ite] using h

def transposeTable {A : Type} {m k : ℕ} (t : Fin m → Fin k → A) : Fin k → Fin m → A :=
  fun j e=>t e j

theorem transpose_law [Fintype A] (p : Fin m → Fin k → PMF A) :
    (independentFields (fun i=>independentFields (p i))).map transposeTable=
      independentFields (fun j=>independentFields (fun i=>p i j)) := by
  let q:=independentFields (fun i=>independentFields (p i))
  let s:=independentFields (fun j=>independentFields (fun i=>p i j))
  apply PMF.ext;intro z
  have atom : (q.map transposeTable) z=q (transposeTable z) := by
    rw [PMF.map_apply,tsum_eq_single (transposeTable z) (fun x hx=>by
      have ne : z≠transposeTable x:=fun eq=>hx (congrArg transposeTable eq).symm
      simp [ne])]
    rw [if_pos (show z=transposeTable (transposeTable z) from rfl)]
  rw [atom,←ENNReal.ofReal_toReal (q.apply_ne_top _),←ENNReal.ofReal_toReal (s.apply_ne_top _)]
  congr 1
  simp only [q,s,fields_mass,transposeTable]
  rw [prod_comm]

theorem fields_list {A : Type} {r : ℕ} (p : Fin r → PMF A) :
    (independentFields p).map List.ofFn=draws (List.ofFn p) := by
  induction r with
  | zero=>simp [independentFields,draws,PMF.pure_map]
  | succ r ih=>
    rw [List.ofFn_succ,draws,independentFields,PMF.map_bind]
    congr 1;funext x
    rw [←ih,PMF.map_comp,PMF.map_comp]
    congr 1;funext z;simp [List.ofFn_succ]

theorem independent_columns (D : ℕ) (rates : Fin k → ℕ → ℚ) :
    (independentFields (fun _ : Fin m=>fieldsFor D rates)).map
      (fun t=>List.ofFn (transposeTable t))=
    draws (List.ofFn (fun j=>independentFields (fun _ : Fin m=>
      independentFields (fun i : Fin (D+2)=>Resources.coin (stageRate (rates j) i))))) := by
  unfold fieldsFor
  change (independentFields _).map (List.ofFn ∘ transposeTable)=_
  rw [←PMF.map_comp,transpose_law,fields_list]

theorem older_tickets_preserved {n : ℕ} (D c : ℕ)
    (permit : Fin k → Vector Bool k → Record n → Bool) (causal : readsEarlier permit)
    (old new : Vector (Option (Departure n)) k) (x : Record n)
    (t u : Fin k → Fin (D+2) → Bool) (pol : ∀j : Fin k,j.val<c → old[j.val]=new[j.val])
    (prior : ∀j : Fin k,j.val<c → t j=u j) :
    bitAgree c (voteBits permit old x (fun j=>takeField D old x j (t j)))
      (voteBits permit new x (fun j=>takeField D new x j (u j))) := by
  apply persistent_votes permit causal _ _ _ pol
  intro j hj
  simp only [takeField,pol j hj,prior j hj]

end MatchingPTAS.CausalCall
