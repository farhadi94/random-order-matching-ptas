import MatchingPTAS.SamplingComparison
import MatchingPTAS.SamplingMasking
import MatchingPTAS.SamplingSuffixBudgets
import MatchingPTAS.SamplingPrefixLoss

/-! # Conditional rank of the public suffix archive on the latent vertex set

The hypotheses describe a realized training history. The public archive hashes
each suffix edge once. Its restriction to the latent set is used only in the
proof; the implementation does not know that set.
-/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset LoadTransfer
variable {n k : ℕ}

set_option maxHeartbeats 300000 in
/-- A history satisfying the estimation, prefix-loss and removal budgets yields
the claimed rank on the same physical suffix hash. The failure probability
is conditional on this history, for arbitrary choice of the comparison matching
before the hash is exposed. -/
theorem frozen_suffix_rank (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (S P : Finset (Edge n)) (hP : IsMatching P) (C F E Bad T H : Finset (Fin n))
    (hCF : C ⊆ F) (hPF : ∀ e ∈ P, e.lo ∈ F ∧ e.hi ∈ F) (hHC : H ⊆ C)
    (high : ∀ e ∈ P ∩ S, e.lo ∉ Bad → e.hi ∉ Bad → (e.lo ∈ T ∧ e.hi ∈ T) ∨ (e.lo ∈ H ∨ e.hi ∈ H))
    (x p : Edge n → ℚ) (hx : ∀ e, 0 ≤ x e) (weights : ∀ e ∈ S, (x e:ℝ) = edgeMass N G a e)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (hz : ∀ e ∉ S, p e = 0)
    (hash : ∀ e ∈ S, min 1 (x e) ≤ p e) (certain : ∀ e ∈ S, e.lo ∈ T → e.hi ∈ T → p e = 1)
    (owner : Edge n → Fin k) (cover : Fin k → Fin n) (hcover : ∀ e ∈ S, e.Incident (cover (owner e))) (hk : 0 < k)
    (L : Fin n → ℝ) (b η A B M u : ℚ) (hb : 0 ≤ b) (hb' : b ≤ 3/2) (hη : 0 ≤ η) (hu : 0 ≤ u)
    (normal : ∀ v ∈ C, v ∉ E → L v ≤ b) (tight : ∀ v ∈ H, 1-(η:ℝ) ≤ L v)
    (score : ∑ v ∈ C, |LoadTransfer.load N G a (eligible C) v - L v| ≤ (A:ℝ))
    (exc : ∑ v ∈ E, LoadTransfer.load N G a (eligible C) v ≤ (B:ℝ))
    (lost : ∑ v ∈ C, (LoadTransfer.load N G a (eligible C) v - edgeLoad S (edgeMass N G a) (eligible C) v) ≤ (M:ℝ)) :
    ((mean p (fun z => if archiveRank (fun e => z e && decide (e ∈ internalEdges S F)) ≤
        ((P.card:ℚ) - (P \ S).card - Bad.card - P.card*η - A - M - 8*(A+B))/33-u then 1 else 0) : ℚ) : ℝ) ≤
      Real.exp (-2*(u:ℝ)^2/k) := by
  classical
  obtain ⟨certainM,Q,hsub,hm,hT,hQ,qc,hcnt⟩ := comparison_partition_strong P S hP Bad T H high
  let mask := internalEdges S F
  let y := restrictedMass S C x
  let ell (v : Fin n) : ℝ := vertexMass y v
  let Lc := LoadTransfer.load N G a (eligible C)
  have hmask (v : Fin n) : ell v = if v ∈ C then edgeLoad S (edgeMass N G a) (eligible C) v else 0 := by
    have eq : edgeLoad S (fun e => (x e:ℝ)) (eligible C) v = edgeLoad S (edgeMass N G a) (eligible C) v := by
      unfold edgeLoad; apply Finset.sum_congr rfl; intro e he; simp only [weights e he]
    unfold ell y; rw [masked_vertex_load,eq]
  have hn (v : Fin n) : 0 ≤ Lc v := Finset.sum_nonneg fun i _ => mul_nonneg (ha i)
    (neighborLoad_nonneg _ _ (fun w => by unfold eligible; split <;> norm_num) v)
  have upper (v : Fin n) : ell v ≤ Lc v := by rw [hmask]; split <;> first | exact suffix_load_le N G a ha S C v | exact hn v
  have out (v : Fin n) (h : v ∉ C) : ell v = 0 := by simp [hmask,h]
  have ll : ∑ v ∈ C, (Lc v-ell v) ≤ M := by
    apply le_trans _ lost; apply Finset.sum_le_sum; intro v hv
    simp only [hmask, if_pos hv, Lc, le_refl]
  have ovR := suffix_excess_budget C E L Lc ell (b:ℝ) A B (by exact_mod_cast hb) hn upper out normal score exc
  have unR := suffix_endpoint_deficit C Q (hQ.trans hHC) L Lc ell (η:ℝ) A M (by exact_mod_cast hη) (fun v hv => tight v (hQ hv)) (fun v _ => upper v) score ll
  have ov : ∑ v, max (vertexMass y v-b) 0 ≤ A+B := by dsimp [ell] at ovR; exact_mod_cast ovR
  have un : ∑ v ∈ Q, max (1-vertexMass y v) 0 ≤ Q.card*η+A+M := by dsimp [ell] at unR; exact_mod_cast unR
  let pf (e : Edge n) : ℚ := if e ∈ mask then p e else 0
  have hynn (e : Edge n) : 0 ≤ y e := by unfold y restrictedMass; split <;> simp [hx]
  have has (e : Edge n) (he : e ∈ internalEdges S C) : e ∈ mask := by
    obtain ⟨hs,hl,hr⟩ := mem_filter.mp he; exact mem_filter.mpr ⟨hs,hCF hl,hCF hr⟩
  have prob (e : Edge n) : min 1 (y e) ≤ pf e ∧ pf e ≤ 1 := by
    by_cases hc : e ∈ internalEdges S C
    · simp only [pf, if_pos (has _ hc), y, restrictedMass, if_pos hc]; exact ⟨hash e (mem_filter.mp hc).1,(hp e).2⟩
    · simp only [y,restrictedMass,if_neg hc, min_eq_right (by norm_num : (0:ℚ) ≤ 1)]
      dsimp [pf]; split <;> first | exact hp e | norm_num
  have zero (e : Edge n) (he : e ∉ S) : pf e = 0 := by simp [pf,hz e he]
  have hc (e : Edge n) (he : e ∈ certainM) : pf e = 1 := by
    obtain ⟨hp',hs⟩ := mem_inter.mp (hsub he)
    have hf : e ∈ mask := mem_filter.mpr ⟨hs,hPF e hp'⟩
    simp [pf,hf,certain e hs (hT e he).1 (hT e he).2]
  have R := suffix_capture_from_loads S owner cover hcover pf y hynn prob zero certainM hm hc Q b (A+B) (Q.card*η+A+M) hb' ov un hk u hu
  have count : (P.card:ℚ) ≤ certainM.card+Q.card+(P \ S).card+Bad.card := by exact_mod_cast hcnt
  let δ := ((P.card:ℚ) - (P \ S).card - Bad.card - P.card*η - A - M - 8*(A+B))/33-u
  have cut : δ ≤ (certainM.card+Q.card-((Q.card*η+A+M)+8*(A+B)))/33-u := by
    dsimp [δ]; nlinarith [mul_le_mul_of_nonneg_right (show (Q.card:ℚ) ≤ P.card by exact_mod_cast qc) hη]
  have transfer := masked_law mask p (fun z => if archiveRank z ≤ δ then 1 else 0)
  change ((mean p (fun z => if archiveRank (fun e => z e && decide (e ∈ mask)) ≤ δ then 1 else 0):ℚ):ℝ) ≤ _
  rw [transfer]
  apply le_trans _ R
  apply Rat.cast_le.mpr
  exact mean_mono pf (fun e => ⟨(le_min (by norm_num) (hynn e)).trans (prob e).1,(prob e).2⟩)
    (fun z => (show (if archiveRank z ≤ δ then (1:ℚ) else 0) ≤ (if archiveRank z ≤ (certainM.card+Q.card-((Q.card*η+A+M)+8*(A+B)))/33-u then 1 else 0) by split_ifs <;> linarith))

end MatchingPTAS.Sampling
