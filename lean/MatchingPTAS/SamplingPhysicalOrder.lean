import MatchingPTAS.SamplingHashCertificate

/-! Reordering original labels within a sampling interval preserves the
trained state and the joint archive event. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset Sampling
variable {n : ℕ}

theorem update_fold_perm (T : Finset (Fin n)) (w : Fin n → ℚ) {a b : List (Edge n)}
    (p : a.Perm b) (s : Vector ℚ n) : a.foldl (update T w) s=b.foldl (update T w) s := by
  apply p.foldl_eq' _ s
  intro x _ y _ st
  apply Vector.ext
  intro i hi
  let v : Fin n := ⟨i,hi⟩
  have twice (a b : Edge n) :
      (update T w (update T w st a) b)[v.val]=st[v.val]+onlineContribution T w a v+onlineContribution T w b v :=
    (update_at T w _ b v).trans (congrArg (fun t=>t+onlineContribution T w b v) (update_at T w st a v))
  exact (twice x y).trans ((add_right_comm _ _ _).trans (twice y x).symm)

structure Batch.SameSample (a b : Batch n) : Prop where
  reference : a.reference=b.reference
  second : a.second.Perm b.second
  third : a.third.Perm b.third

theorem step_same_sample (cfg : Config n) (i : ℕ) (s : State n) {a b : Batch n} (p : a.SameSample b) :
    step cfg i s a=step cfg i s b := by
  have loads : balances cfg i s a=balances cfg i s b := by
    unfold balances
    rw [p.reference,update_fold_perm _ _ p.second]
  simp only [step,loads,update_fold_perm _ _ p.third]

theorem run_same_samples (cfg : Config n) (a b : ℕ→Batch n) (N : ℕ) (h : ∀i<N,(a i).SameSample (b i)) :
    run cfg a N=run cfg b N := by
  induction N with
  | zero=>rfl
  | succ i ih=>
    rw [run,run,ih (fun j hj=>h j (by omega)),step_same_sample _ _ _ (h i (by omega))]

end MatchingPTAS.SamplingDriver

namespace MatchingPTAS.Acquisition
open Finset SamplingDriver LoadTransfer Sampling
variable {n : ℕ}

theorem suffix_same_samples (cfg : Config n) (N : ℕ) (a b : Input n)
    (samples : ∀i<N,(a.training i).SameSample (b.training i)) (endSet : a.suffix.toFinset=b.suffix.toFinset)
    (F : Finset (Fin n)) (hard small : ℕ) (target : ℚ) :
    arrivalBias cfg N a.training=arrivalBias cfg N b.training ∧
    (∀z,rawSelected a z=rawSelected b z ∧ returned hard a z=returned hard b z) ∧
    suffixFailure cfg N a F hard small target=suffixFailure cfg N b F hard small target := by
  have p : arrivalBias cfg N a.training=arrivalBias cfg N b.training := by
    simp only [arrivalBias,run_same_samples cfg _ _ N samples]
  have same (z) : rawSelected a z=rawSelected b z ∧ returned hard a z=returned hard b z := by
    simp only [rawSelected,returned,archive_exact,endSet,and_self]
  refine ⟨p,same,?_⟩
  unfold suffixFailure
  simp only [p,fun z=>(same z).1,fun z=>(same z).2]

end MatchingPTAS.Acquisition
