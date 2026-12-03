import MatchingPTAS.SmallRankController
import MatchingPTAS.ResourceFastMatching

/-! Every live block sends at most one matching to the merge routine. The
small-input branch can run the same bounded-radius decoder as a full copy. -/
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength Resources

theorem fast_buffer_answer (q : List (Record n)) (L W : ℕ) :
    fastDecode (edgeSet q.toFinset) (bufferUnits q) L (W*n) ∅=bufferAnswer L W q := fastDecode_eq ..

theorem poly_bank_matching (A : Fin d→Labeled n) (N : Fin d→ℕ) (pick : ℕ→Fin d) (cap L W : ℕ)
    (valid : ∀i,AlwaysMatching (A i)) : AlwaysMatching (polyBank A N pick cap L W) := by
  intro s M hm
  change M∈(if s.count≤cap then PMF.pure (bufferRecords L W s.buf) else (A (pick s.count)).finish (s.branch (pick s.count))).support at hm
  split at hm
  · rw [(PMF.mem_support_pure_iff _ _).mp hm,buffer_records_project];exact (buffer_feasible ..).2
  · exact valid _ _ M hm

theorem by_horizon_matching (threshold L W : ℕ) (big : ℕ→Labeled n) (N : ℕ)
    (valid : ∀j,j≤n*n → AlwaysMatching (big j)) : AlwaysMatching (byHorizon n threshold L W big N) := by
  unfold byHorizon;split
  · apply poly_bank_matching;intro _
    exact archive_always_matching (fun (_ : Bank n 0 0) _ _ => false) (fun _ => 1) 0 0
  · exact valid _ (min_le_right _ _)

theorem physical_merge_size (G : GraphInput n) (hb : 1<b) (hn : 0<n)
    (threshold shortRadius endRadius W cap : ℕ) (big : ℕ→Labeled n) (f : ℝ) (hf : 1<f)
    (valid : ∀j,j≤n*n → AlwaysMatching (big j)) :
    let sub := polyUnknown (byHorizon n threshold shortRadius W big) f hf cap endRadius W
    ∀u∈(packets G b sub).support, (∑k∈u.keys,(lookup u k).card)≤b*(b+Nat.log b n+1)*n := by
  intro sub u obs
  apply all_return_sizes sub _ G u obs hn hb
  apply poly_bank_matching
  intro i;exact by_horizon_matching _ _ _ _ _ valid

end MatchingPTAS.WeightBlocks
