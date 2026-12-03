import MatchingPTAS.CausalPublicSpace

/-! The block and prefix wrappers preserve the between-record space bound
when retries are capped. A bounded copy needs only an injection of its
reachable states into those already encoded for the ideal copy. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength WeightBlocks

theorem retry_space {b : ℕ} (hb : 20≤b) {τ : ℚ} (t : TuningInput (b^b) τ) (I Q K : ℕ) :
    ∃Z E : ℕ,∀(n B h s e : ℕ),0<n →
      let Λ:=logBudget n h
      let T:=publicThreshold t I n (h+1) b K
      ∀big : ℕ→Labeled n,
        (∀j,j≤n*n → Nonempty (InputStates (big j).core (b^b) (n*n) ↪
          InputStates (t.labeled I n (h+1) Q j inputUnits).core (b^b) (n*n))) →
        Nonempty (InputStates (wrapped hb n T s e h big) B (n*n) ↪ Fin (2^(Z*n*Λ^E*(B+Λ)))) := by
  obtain ⟨A₀,threshold⟩:=threshold_size t I b K
  obtain ⟨A₁,copy⟩:=t.known_space I Q
  let E:=max (t.rankGate I).exponent 4
  let A:=max (A₀*2^E) (2*A₁*2^4)
  have positive : 0<E:=lt_of_lt_of_le (by decide : 0<4) (le_max_right _ _)
  obtain ⟨Z,wrap⟩:=persistent_space b A E hb positive
  refine ⟨Z,E+2,?_⟩
  intro n B h s e hn Λ T big inject
  let Λ':=logBudget n (h+1)
  have pl : 0<Λ:=Nat.succ_pos _
  have next : Λ'≤2*Λ:=by dsimp [Λ',Λ,logBudget];omega
  have power (i : ℕ) (small : i≤E) : Λ'^i≤2^i*Λ^E:=by
    calc
      _ ≤ (2*Λ)^i:=Nat.pow_le_pow_left next i
      _ ≤ _:=by rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pl small)
  have lim : T≤A*Λ^E:=by
    have p:=power (t.rankGate I).exponent (le_max_left _ _)
    calc
      _ ≤ _:=threshold n (h+1)
      _ ≤ A₀*(2^(t.rankGate I).exponent*Λ^E):=Nat.mul_le_mul_left _ p
      _ ≤ _:=by rw [←Nat.mul_assoc];apply Nat.mul_le_mul_right;exact (Nat.mul_le_mul_left A₀ (Nat.pow_le_pow_right (by decide) (le_max_left _ _))).trans (le_max_left _ _)
  apply wrap hn B h T s e lim big
  intro j supported
  obtain ⟨a⟩:=inject j supported
  obtain ⟨enc⟩:=copy n (h+1) (b^b) j hn supported inputUnits
  have pp:=power 4 (le_max_right _ _)
  have pB : b^b+Λ'≤2*(b^b+Λ):=by omega
  have len : A₁*n*Λ'^4*(b^b+Λ')≤A*n*Λ^E*(b^b+Λ):=by
    calc
      _ ≤ A₁*n*(2^4*Λ^E)*(2*(b^b+Λ)):=Nat.mul_le_mul (Nat.mul_le_mul_left _ pp) pB
      _ = (2*A₁*2^4)*n*Λ^E*(b^b+Λ):=by ring
      _ ≤ _:=by gcongr;exact le_max_right _ _
  exact ⟨a.trans (enc.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) len)))⟩

end MatchingPTAS.CausalCall
