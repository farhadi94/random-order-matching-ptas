import MatchingPTAS.ResourceKernel
import MatchingPTAS.ResourceView
import MatchingPTAS.SamplingDriver

/-! # Integer cursor implementation of the sampling controller's actual score -/
namespace MatchingPTAS.Resources
open SamplingDriver LocalPatterns Concentration
variable {n : ℕ}

private theorem allGet (xs : List (Edge n)) : Finset.univ.image xs.get=xs.toFinset := by
  ext e;simp [List.mem_iff_get]

/-- Score table coefficients for supports no larger than the driver's cutoff.
The rank bound from concentration and the finite-coefficient precision result
may have chosen different support bounds; the physical cursor implements the
driver's actual cutoff in either case. -/
theorem driver_counter (P : Polynomial ℚ) (K : ℕ) :
    ∃C A : ℕ,0<C ∧ ∀ {n} (cfg : Config n) (i : ℕ) (v : Fin n) (es : List (Edge n)) (_nd : es.Nodup)
      (f : Finset (Edge n)→ℚ) (_binary : ∀T,f T=0 ∨ f T=1)
      (_source : ∀T,cfg.score v T=rawScore P f K T^2)
      (table : Vector ℚ (cfg.support+1)) (_init : ∀j : Fin (cfg.support+1),table[j.val]=P.eval (j.val:ℚ))
      {a d : ℕ} (_pa : 0<a) (_pd : 0<d) (_ad : a≤d) (_rate : cfg.referenceRate i=(a:ℚ)/d),
      let pol := fun j => if h : j<cfg.support+1 then table[j] else 0
      let rows := readView es v cfg.radius
      let num := stageCounter rows.get (tableCoeff pol f K) cfg.support C a d
      ((num:ℚ)/((C:ℚ)*(a:ℚ)^cfg.support))/(cfg.candidateRate i) =
          refEstimate cfg i es.toFinset v ∧
      |num|≤ (cfg.support+1:ℕ)*((rows.length+1:ℤ)^cfg.support*((A:ℤ)*(d:ℤ)^cfg.support)) := by
  obtain ⟨_,C,A,pC,enc⟩ := squared_coefficient_precision P K
  refine ⟨C,A,pC,?_⟩
  intro n cfg i v es nd f binary source table init a d pa pd ad rate
  let D := cfg.support
  let rows := readView es v cfg.radius
  let co := coeff (fun T=>rawScore P f K T^2)
  let limited := fun T : Finset (Edge n) => if T.card≤D then co T else 0
  have cert (S : Finset (Edge n)) : (S.card≤D ∨ limited S=0) ∧ ∃z : ℤ,limited S=z/(C:ℚ) ∧ |z|≤A := by
    by_cases h : S.card≤D
    · exact ⟨.inl h,by simpa [limited,h,co] using (enc f binary S).2⟩
    · exact ⟨.inr (by simp [limited,h]),⟨0,by simp [limited,h]⟩⟩
  have ndRows : rows.Nodup := nd.filter _
  let pol := fun j => if h : j<D+1 then table[j] else 0
  have exactCounter : stageCounter rows.get (tableCoeff pol f K) D C a d = stageCounter rows.get limited D C a d :=
    (tableCounter_spec rows.get P f K D C a d table init).trans
      (stageCounter_agrees rows.get co limited D C a d (fun S h=>by simp [limited,h]))
  have numEq := stageCounter_spec rows.get ndRows.injective_get limited pa pd pC (cert:=cert)
  simp only [allGet,rows,readView_eq] at numEq
  change ((stageCounter rows.get (tableCoeff pol f K) D C a d:ℚ)/_)/_= _ ∧ _
  rw [exactCounter]
  refine ⟨?_,stageCounter_bound rows.get limited pC ad (fun S=>(cert S).2)⟩
  unfold refEstimate
  apply congrArg (· / cfg.candidateRate i)
  rw [numEq,rate]
  simp only [smallSupports,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S.card≤D
  · rw [if_pos h,show limited S=coeff (cfg.score v) S from by
      simpa [limited,h,co] using congrArg (fun g=>coeff g S) (funext source).symm]
  · have h' : ¬ S.card≤cfg.support := h
    simp [limited,h,h']

end MatchingPTAS.Resources
