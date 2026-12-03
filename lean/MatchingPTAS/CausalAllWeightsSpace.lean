import MatchingPTAS.CausalKnownSpace
import MatchingPTAS.CausalConfidenceBudget
import MatchingPTAS.WeightPersistentSpace

/-! The persistent-space bound for arbitrary positive rational weights and
an unknown stream length, with the actual configured sampler installed in
every live shift and horizon. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources WeightBlocks

def inputUnits (x : Record n) : ℕ := x.weight.num.toNat

theorem integer_table (G : GraphInput n) (W : ℕ) (bounded : IntegerInput G W) :
    ∃w : Edge n→ℕ, (∀e∈G.edges,1≤w e ∧ w e≤W) ∧ (∀e∈G.edges,G.w e=(w e:ℚ)) ∧
      ∀x∈G.records,inputUnits x=w x.edge := by
  let w:=fun e=>(G.w e).num.toNat
  have pair (e) (he : e∈G.edges) : (1≤w e ∧ w e≤W) ∧ G.w e=(w e:ℚ) := by
    obtain ⟨z,eq,hz,small⟩:=bounded e he
    simpa [w,eq] using (show (1≤z ∧ z≤W) ∧ (z:ℚ)=z from ⟨⟨hz,small⟩,rfl⟩)
  exact ⟨w,fun e he=>(pair e he).1,fun e he=>(pair e he).2,fun x hx=>congrArg (fun q:ℚ=>q.num.toNat) ((G.mem_records x).mp hx).2⟩

def publicThreshold {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n h b K : ℕ) :=
  ⌈(t.rankGate I).coefficient⌉₊*(1+riskLog (level b n h) n K)^(t.rankGate I).exponent

theorem public_gate_le {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n h b K : ℕ) :
    (t.rankGate I).value (riskLog (level b n h) n K)≤(publicThreshold t I n h b K:ℝ) := by
  unfold RankCutoff.value publicThreshold
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem threshold_size {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I b K : ℕ) :
    ∃A : ℕ,∀n h,publicThreshold t I n h b K≤A*logBudget n h^(t.rankGate I).exponent := by
  let gate:=t.rankGate I
  let upper : RankCutoff:=⟨(⌈gate.coefficient⌉₊:ℕ),gate.exponent⟩
  obtain ⟨A,small⟩:=polynomial_rank_threshold upper K (2*b+3) ⌈gate.coefficient⌉₊ le_rfl
  refine ⟨A,?_⟩
  intro n h
  have convert : ((publicThreshold t I n h b K:ℕ):ℝ)=upper.value (riskLog (level b n h) n K) := by
    simp only [publicThreshold,upper,gate,RankCutoff.value,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [convert]
  apply small
  have one : 1≤logBudget n h := Nat.succ_pos _
  have constant:=Nat.mul_le_mul_left (2*b+2) one
  unfold level;unfold logBudget at *;nlinarith only [constant,one]

theorem all_weight_space {b : ℕ} (hb : 20≤b) {τ : ℚ} (t : TuningInput (b^b) τ) (I Q K : ℕ) :
    ∃Z E : ℕ,∀n B h sRadius eRadius,0<n →
      let T:=publicThreshold t I n h b K
      let big:=fun N=>t.labeled I n h Q N inputUnits
      let M:=wrapped hb n T sRadius eRadius h big
      Nonempty (InputStates M B (n*n) ↪ Fin (2^(Z*n*logBudget n h^E*(B+logBudget n h)))) := by
  obtain ⟨A0,tCap⟩:=threshold_size t I b K
  obtain ⟨A1,copy⟩:=t.known_space I Q
  let A:=max A0 A1
  let C:=max (t.rankGate I).exponent 4
  have pc : 0<C := lt_of_lt_of_le (by decide : 0<4) (le_max_right _ _)
  obtain ⟨Z,wrap⟩:=persistent_space b A C hb pc
  refine ⟨Z,C+2,?_⟩
  intro n B h sRadius eRadius hn T big machine
  let Λ:=logBudget n h
  have pos : 1≤Λ := Nat.succ_pos _
  have threshold : T≤A*Λ^C := (tCap n h).trans (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right pos (le_max_left _ _)))
  apply wrap hn B h T sRadius eRadius threshold big
  intro j reach
  obtain ⟨enc⟩:=copy n h (b^b) j hn reach inputUnits
  have bits : A1*n*Λ^4*((b^b)+Λ)≤A*n*Λ^C*((b^b)+Λ) := Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (le_max_right _ _)) (Nat.pow_le_pow_right pos (le_max_right _ _)))
  exact ⟨enc.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) bits))⟩

end MatchingPTAS.CausalCall
