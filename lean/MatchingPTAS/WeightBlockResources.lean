import MatchingPTAS.WeightBlockProbability
import MatchingPTAS.WeightArchiveLabels

/-! The terminal decoder holds at most one matching per live block. This
bound holds on every supported run of the archive decoder. -/
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength Resources
variable {n b : ℕ}

def AlwaysMatching (A : Labeled n) := ∀ s, ∀ Q ∈ (A.finish s).support, IsMatching (edgeSet Q)

theorem archive_always_matching {k cap : ℕ} (select : Bank n k cap → Fin k → Record n → Bool)
    (units : Record n → ℕ) (L W : ℕ) : AlwaysMatching (labeledArchive select units L W) := by
  intro s M hm
  change M ∈ (PMF.pure (selectedRecords s (finishBank s units L W))).support at hm
  simp only [PMF.support_pure,Set.mem_singleton_iff] at hm; subst M
  have hf : Feasible (retainedGraph s) (finishBank s units L W) := by
    apply (decode_complete (retainedGraph s) ∅ (retainedWeight s units) L 0
      (fun M _ gap => by
        have pos : (0:ℝ) ≤ (Improvement.value (retainedWeight s units) M:ℝ) := by positivity
        simp only [Improvement.value,Finset.sum_empty,Nat.cast_zero,add_zero] at gap
        exact (not_lt_of_ge pos gap).elim) (W*n) ∅
      ⟨empty_subset _,by intro v e he; simp at he⟩ (by simp [Improvement.value]) (by norm_num)).1
  have he : edgeSet (selectedRecords s (finishBank s units L W))=finishBank s units L W :=
    (selectedRecords_spec s _ hf.1).2
  rw [he];exact hf.2

theorem bank_always_matching {d : ℕ} (A : Fin d → Labeled n) (good : ∀i, AlwaysMatching (A i))
    (N : Fin d → ℕ) (pick : ℕ → Fin d) (cap : ℕ) : AlwaysMatching (labeledBank A N pick cap) := by
  intro s M hm
  change M ∈ (if s.count ≤ cap then PMF.pure (bufferedLabels s.buf) else (A (pick s.count)).finish (s.branch (pick s.count))).support at hm
  split_ifs at hm with small
  · simp only [PMF.support_pure,Set.mem_singleton_iff] at hm; subst M
    rw [buffered_projection]
    exact (optimumMatching_spec _ _).1.2
  · exact good _ _ M hm

theorem all_return_sizes (A : Labeled n) (always : AlwaysMatching A) (G : GraphInput n)
    (u : Packet b n) (hu : u ∈ (packets G b A).support) (hn : 0<n) (hb : 1<b) :
    (∑ k ∈ u.keys, (lookup u k).card) ≤ b*(b+Nat.log b n+1)*n := by
  have keys := packet_keys G A u hu
  have size (k : Key b) (hk : k ∈ u.keys) : (lookup u k).card ≤ n := by
    let B := input G b k.1 k.2
    have sup : lookup u k ∈ (labeledOutput A B).support := by
      rw [←packet_marginal G A k (keys ▸ hk)]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨u,hu,rfl⟩
    have sub := output_retained A B _ sup
    obtain ⟨q,_,hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp sup
    obtain ⟨s,_,hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    exact matching_record_count B _ sub (always s _ hs)
  apply (sum_le_sum size).trans
  simp only [sum_const,nsmul_eq_mul,keys]
  exact Nat.mul_le_mul_right _ (live_count G hn hb)

end MatchingPTAS.WeightBlocks
