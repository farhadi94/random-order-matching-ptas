import MatchingPTAS.OuterCutSwitch

/-! Prefix loss, the actual inner matching algorithm, and combining its
output with the reserved seed matching on the physical general graph. -/
namespace MatchingPTAS.OuterCut
open Finset Improvement PriceRound
variable {n : ℕ}

/-- The same fixed prefix of P pays for every later inner call. Membership
in the old stored subgraph exempts a label from the prefix loss. -/
theorem missed_prefix {G H K J P Q early : Finset (Edge n)} (w : Edge n → ℕ)
    (hQ : Q ⊆ G) (source : Q \ H ⊆ P) (stored : H ⊆ K)
    (available : ∀ e ∈ G, e ∉ early → e ∈ K ∪ J) :
    mass w Q ≤ mass w (Q ∩ (K ∪ J)) + mass w (P ∩ early) := by
  let A := Q ∩ (K ∪ J)
  have sub : Q \ A ⊆ P ∩ early := by
    intro e he
    obtain ⟨hq,hn⟩ := mem_sdiff.mp he
    have hnot : e ∉ K ∪ J := fun hk => hn (mem_inter.mpr ⟨hq,hk⟩)
    have nh : e ∉ H := fun h => hnot (mem_union_left _ (stored h))
    exact mem_inter.mpr ⟨source (mem_sdiff.mpr ⟨hq,nh⟩),by
      by_contra h; exact hnot (available e (hQ hq) h)⟩
  have split := sum_sdiff (show A ⊆ Q from inter_subset_left) (f := fun e => (w e:ℝ))
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun e => (w e:ℝ)) sub (fun _ _ _ => by positivity)
  change (∑ e ∈ Q, (w e:ℝ)) ≤ (∑ e ∈ A, (w e:ℝ))+_
  unfold mass
  linarith

/-- Matching guarantee needed from one complete sequence of inner rounds.
Its comparator is allowed to depend on the already chosen cut and seed. -/
def Inner (G H H' M P : Finset (Edge n)) (w : Edge n → ℕ) (χ : Fin n → Bool) (err : ℝ) : Prop :=
  ∀ Q, Feasible (select G (free M χ) χ) Q → Q \ H ⊆ P →
    ∃ X, Feasible (select H' (free M χ) χ) X ∧ mass w Q ≤ mass w X+err

/-- The inner contract follows from the checked bipartite iteration on the
original graph. Only the single prefix loss of P enters its hypotheses. -/
theorem inner_from_rounds (W : ℕ) (hW : 0 < W) (τ β : ℝ) (ht : 0 < τ)
    (ht' : τ ≤ 1/32) (hb : 0 < β) :
    let m := 4*τ/W
    let k := 1/τ
    let N := roundCount W τ β
    ∃ radius : ℕ → ℕ, ∀ {n : ℕ} (G H H' M P early : Finset (Edge n)) (w : Edge n → ℕ)
      (χ : Fin n → Bool) (a : ℕ → RoundData n) (degree : ℕ → ℕ),
      (∀ i, (a i).G=G ∧ (a i).w=w ∧ (a i).W=W) →
      (∀ i ≤ N, (a i).F=free M χ ∧ (a i).side=χ) →
      (a N).K ⊆ H' →
      (∀ i < N, (a i).newGraph = (a (i+1)).old) →
      (∀ i < N, ∀ v, (Price.incidentEdges (a i).view v).card ≤ degree i) →
      (∀ i < N, H ⊆ (a i).K) →
      (∀ i < N, ∀ e ∈ G, e ∉ early → e ∈ (a i).K ∪ (a i).J) →
      mass w (P ∩ early) ≤ τ*opt G w →
      (∀ i < N, ((a i).Y.card:ℝ) ≤ tolerance W τ β*opt G w) →
      (∀ i < N, (a i).Capture τ β (Price.priceIterates (a i).view (a i).wr W
        (1/(m+k*degree i)) m k (radius (degree i)))) →
      Inner G H H' M P w χ (32*τ*opt G w) := by
  obtain ⟨T,run⟩ := terminal_matching W hW τ β ht ht' hb
  refine ⟨T,?_⟩
  intro n G H H' M P early w χ a degree hbase hcut hout hchain hd hold havail hprefix hy hsample Q hQ source
  let N := roundCount W τ β
  have feasible (i) (hi : i ≤ N) : Feasible (select G (a i).F (a i).side) Q := by
    obtain ⟨hf,hχ⟩ := hcut i hi
    rwa [hf,hχ]
  have missed (i) (hi : i < N) :
      mass w Q ≤ mass w (Q ∩ ((a i).K ∪ (a i).J))+τ*opt G w :=
    (missed_prefix w (fun _ he => (mem_filter.mp (hQ.1 he)).1) source (hold i hi) (havail i hi)).trans
      (add_le_add (le_refl _) hprefix)
  obtain ⟨X,hX,hgain⟩ := run G Q w a degree hbase hchain feasible hd missed hy hsample
  refine ⟨X,⟨?_,hX.2⟩,hgain⟩
  intro e he
  obtain ⟨hK,hcross,hL,hR⟩ := mem_filter.mp (hX.1 he)
  obtain ⟨hf,hχ⟩ := hcut N (le_refl _)
  exact mem_filter.mpr ⟨hout hK,hχ ▸ hcross,hf ▸ hL,hf ▸ hR⟩

private theorem cast_value (w : Edge n → ℕ) (M : Finset (Edge n)) : (value w M:ℝ)=mass w M := by
  simp [value,mass]

/-- The returned matching really lies in H' and has the entire reserved
part of the original seed. -/
theorem outer_progress {G H H' M P : Finset (Edge n)} (w : Edge n → ℕ) (χ : Fin n → Bool)
    (hM : Feasible H M) (grow : H ⊆ H') (Q : Finset (Edge n))
    (hQ : Feasible (select G (free M χ) χ) Q) (source : Q \ H ⊆ P)
    (gain seedLoss innerLoss : ℝ) (hseed : opt H w ≤ mass w M+seedLoss)
    (win : mass w (crossing M χ)+gain ≤ mass w Q)
    (inner : Inner G H H' M P w χ innerLoss) :
    ∃ R, Feasible H' R ∧ reserved M χ ⊆ R ∧
      opt H w + gain-seedLoss-innerLoss ≤ mass w R := by
  obtain ⟨X,hx,hg⟩ := inner Q hQ source
  obtain ⟨hf,hsum⟩ := combine_reserved χ w hM grow hx
  have hs : (value w (reserved M χ ∪ X):ℝ)=value w (reserved M χ)+(value w X:ℝ) := by exact_mod_cast hsum
  have hm : (value w M:ℝ) = value w (reserved M χ)+(value w (crossing M χ):ℝ) := by
    exact_mod_cast value_split M χ w
  simp only [cast_value] at hs hm
  exact ⟨_,hf,subset_union_left,by linarith⟩

end MatchingPTAS.OuterCut
