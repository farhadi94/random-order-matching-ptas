import MatchingPTAS.ResourceKnownController
import MatchingPTAS.ResourceActualQuotas
import MatchingPTAS.ResourceKernel

/-! # A run-wide bound on the expensive table and replay requests -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

private theorem dedup_length {A : Type} [BEq A] (xs : List A) : xs.eraseDups.length≤xs.length := by
  have aux (l a : List A) :
      (List.eraseDupsBy.loop (· == ·) l a).length≤l.length+a.length := by
    induction l generalizing a with
    | nil=>simp [List.eraseDupsBy.loop]
    | cons x xs ih=>
      unfold List.eraseDupsBy.loop;split
      · have h:=ih a;simp;omega
      · have h:=ih (x::a);simp at h ⊢;omega
  simpa [List.eraseDups,List.eraseDupsBy] using aux xs []

theorem protected_rows_le (s : Vector (Box (Record n) cap) k) :
    (sourceRows s).length≤k*cap := by
  have col (xs : List (Fin k)) :
      (xs.flatMap (fun j=>s[j.val].rows)).length≤xs.length*cap := by
    induction xs with
    | nil=>simp
    | cons j tail ih=>
      have one:=(s[j.val]).rows_le
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul];omega
  exact (dedup_length _).trans (by simpa [retained] using col (List.finRange k))

theorem replay_rows_le (code : CopyCode n k cap b) (s : Frame n k cap b) (g : Fin k) :
    (visible code s g).length ≤ k*cap ∧
    ((visible code s g).filter (surviving s.censors[g.val])).length ≤ k*cap := by
  have h : (visible code s g).length≤k*cap := (List.length_filter_le _ _).trans (protected_rows_le s.boxes)
  exact ⟨h,(List.length_filter_le _ _).trans h⟩

/-- A list of arbitrary actual stage calls. Each table computation makes
the indicated number of local predicate queries, even when the sample
has much higher maximum degree than predicted by the analysis. -/
structure KernelJob (n cap : ℕ) where
  rows : List (Edge n)
  fits : rows.length≤cap
  inner : ℕ
  support : ℕ

def KernelJob.cost (j : KernelJob n cap) := stageCalls j.rows.get j.inner j.support

theorem calls_over_run (jobs : List (KernelJob n cap)) (W D : ℕ) (bound : jobs.length≤k*W)
    (limits : ∀j∈jobs,j.support≤D) :
    (jobs.map KernelJob.cost).sum ≤ k*W * (n*((D+1)*(cap+1)^D*(2^D*(2^D*2^D)))) := by
  let H := n*((D+1)*(cap+1)^D*(2^D*(2^D*2^D)))
  have single (j : KernelJob n cap) (hd : j.support≤D) : j.cost≤H := by
    have e1 := Nat.pow_le_pow_left (Nat.succ_le_succ j.fits) j.support
    have e2 := Nat.pow_le_pow_right (by omega : 0<cap+1) hd
    have e3 := Nat.pow_le_pow_right (by decide : 0<2) hd
    apply (stageCalls_le j.rows.get j.inner j.support).trans
    exact Nat.mul_le_mul_left n (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.succ_le_succ hd) (e1.trans e2)) (Nat.mul_le_mul e3 (Nat.mul_le_mul e3 e3)))
  have total (xs : List (KernelJob n cap)) (fit : ∀j∈xs,j.support≤D) :
      (xs.map KernelJob.cost).sum≤xs.length*H := by
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      have one := single x (fit x List.mem_cons_self)
      have rest := ih (fun y hy=>fit y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega
  exact (total jobs limits).trans (Nat.mul_le_mul_right H bound)

/-- The deterministic program length is independent of all physical
records and every random quota. -/
theorem scheduled_bound (gs : List (Fin k)) (S : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ)
    (s : ℕ) (mx : ∀g∈gs,S g≤s) :
    (gs.flatMap (fun g=>groupPlan g (S g) (p g) (t g))).length≤gs.length*(4*s+2) := by
  induction gs with
  | nil=>simp
  | cons g gs ih=>
    have h := mx g List.mem_cons_self
    have rest := ih (fun j hj=>mx j (List.mem_cons_of_mem _ hj))
    simp only [List.flatMap_cons,List.length_append,groupPlan_length,List.length_cons];rw [Nat.add_mul,one_mul];omega

end MatchingPTAS.Resources
