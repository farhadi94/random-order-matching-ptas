import MatchingPTAS.WeightOriginalRouter
import MatchingPTAS.WeightOriginalStorage
import MatchingPTAS.WeightOriginalTableLimit

/-! The same router that compares candidates by their original weights
admits a near-linear encoding on every prefix, including the label table. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources WeightBlocks UnknownLength WeightSparseBank

theorem original_prefix_space {b : ℕ} (hb : 20≤b) {τ : ℚ} (t : TuningInput (b^b) τ) (I Q : ℕ) :
    ∃C E : ℕ,∀n B h s e tries,0<n →
      let Λ:=logBudget n h
      let T:=publicThreshold t I n (h+1) b (t.errorCount I)
      let r:=fairResidentPlan t hb I n h Q T s e tries
      let M:=originalRouter (by omega : 1<b) r
      Nonempty (InputStates M B (n*n) ↪ Fin (2^(C*n*Λ^E*(B+Λ)))) := by
  have base : 1<b:=by omega
  obtain ⟨Z,d,capRows⟩:=original_table_limit base t I
  obtain ⟨Y,f,coreSpace⟩:=retry_space hb t I Q (t.errorCount I)
  let E:=max d f
  refine ⟨Y+3*Z,E,?_⟩
  intro n B h s e tries hn Λ T r M
  let A:=routedFairChild t hb I n h Q T s e tries
  let big:=fun N=>t.fairLabeled I n (h+1) Q N tries inputUnits
  obtain ⟨core⟩:=coreSpace n B h s e hn big (by
    intro j _
    exact ⟨{toFun:=fun u=>⟨u.1,by
                  obtain ⟨xs,len,small,live⟩:=u.2
                  exact ⟨xs,len,small,t.fair_prefix I n (h+1) Q j tries inputUnits xs live⟩⟩
            inj':=fun _ _ eq=>Subtype.ext (Subtype.mk.inj eq)}⟩)
  let cap:=Z*n*Λ^d
  have area (xs : List (Record n)) (z : State (Key b) A.core.State)
      (live : z∈(run (rules n b) A.core.start (step A) xs).support) : (residentKeys r z).card≤cap:=by
    apply (reached_residents r xs z live).trans
    rw [shape_law _ _ _ xs z live]
    exact (Nat.mul_le_mul (prefix_count hn base xs) (fair_resident_size t hb I n h Q T s e tries)).trans (capRows n h hn)
  have pos : 0<Λ:=Nat.succ_pos _
  have ids : n≤2^Λ:=(Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [Λ,logBudget];omega))
  obtain ⟨enc⟩:=keep_original_storage (machine b base A) (residentKeys r) (storedPacket _) (by
    intro z hz;obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hz;exact resident_keys_empty r)
    (fun z x u hu=>resident_keys_step r z x u hu) B (n*n) cap Λ (Y*n*Λ^f*(B+Λ)) ids (fun xs _=>area xs) core
  have width : (Λ+Λ)+(B+B)+1≤3*(B+Λ):=by omega
  have p:=Nat.mul_le_mul_left (Z*n) (Nat.pow_le_pow_right pos (le_max_left d f))
  have q:=Nat.mul_le_mul_left (Y*n) (Nat.pow_le_pow_right pos (le_max_right d f))
  have bits : Y*n*Λ^f*(B+Λ)+((Λ+Λ)+(B+B)+1)*cap≤(Y+3*Z)*n*Λ^E*(B+Λ):=by
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ q) (Nat.mul_le_mul width p)).trans_eq
    dsimp only [E];ring
  exact ⟨enc.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) bits))⟩

end MatchingPTAS.CausalCall
