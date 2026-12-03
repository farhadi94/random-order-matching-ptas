import MatchingPTAS.CausalTunedProgram

/-! One capacity for every physical box. It pays for a complete incoming
reference archive and for the output of any successful acquisition. -/
namespace MatchingPTAS.CausalCall
open Finset OuterCut
variable {W : ℕ} {τ : ℚ} (t : TuningInput W τ)

noncomputable def TuningInput.capacityFactor (I : ℕ) : ℕ :=
  1+(∑o : Fin (outerRounds t.gain),(t.outerFactor I o+1))+
    ∑v : Fin (outerRounds t.gain)×Fin I,((t.innerFactor I v.1 v.2+1)+(t.innerAt I v.1 v.2).archive)

noncomputable def TuningInput.capacity (I n : ℕ) := t.capacityFactor I*n+1

theorem TuningInput.capacity_outer (I n r : ℕ) (o : Fin (outerRounds t.gain)) (small : r≤n) :
    (t.outerFactor I o+1)*r<t.capacity I n := by
  have bound:=single_le_sum (f:=fun j : Fin (outerRounds t.gain)=>t.outerFactor I j+1)
    (fun _ _=>Nat.zero_le _) (mem_univ o)
  have le : t.outerFactor I o+1≤t.capacityFactor I := by unfold TuningInput.capacityFactor;omega
  exact Nat.lt_succ_of_le (Nat.mul_le_mul le small)

theorem TuningInput.capacity_inner (I n r : ℕ) (o : Fin (outerRounds t.gain)) (i : Fin I) (small : r≤n) :
    (t.innerFactor I o i+1)*r<t.capacity I n ∧ (t.innerAt I o i).archive*r<t.capacity I n := by
  have bound:=single_le_sum (f:=fun v : Fin (outerRounds t.gain)×Fin I=>(t.innerFactor I v.1 v.2+1)+(t.innerAt I v.1 v.2).archive)
    (fun _ _=>Nat.zero_le _) (mem_univ (o,i))
  dsimp only at bound
  have a : t.innerFactor I o i+1≤t.capacityFactor I := by unfold TuningInput.capacityFactor;omega
  have b : (t.innerAt I o i).archive≤t.capacityFactor I := by unfold TuningInput.capacityFactor;omega
  exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul a small),Nat.lt_succ_of_le (Nat.mul_le_mul b small)⟩

theorem TuningInput.capacity_linear (I n : ℕ) (pos : 0<n) : t.capacity I n≤(t.capacityFactor I+1)*n := by
  unfold TuningInput.capacity;rw [Nat.succ_mul];omega

end MatchingPTAS.CausalCall
