import MatchingPTAS.PrefixWrapper

/-! Unknown stream length for bounded weights. The selected branch is a
fixed-length one-pass machine, and the exact fallback uses only observed
records. Both are tested under the original GraphInput.uniformOrder. -/
namespace MatchingPTAS.UnknownLength
open Finset PrefixOrders
variable {n : ℕ}

def observedWeight (q : List (Record n)) (e : Edge n) : ℚ :=
  ∑ x ∈ q.toFinset, if x.edge=e then x.weight else 0

noncomputable def fromBuffer (q : List (Record n)) := optimumMatching (edgeSet q.toFinset) (observedWeight q)

theorem buffer_optimal (G : GraphInput n) (q : List (Record n)) (hq : q ∈ G.orders) :
    Feasible G.edges (fromBuffer q) ∧ weight G.w (fromBuffer q)=optimumWeight G.edges G.w := by
  have hset : q.toFinset=G.records := order_set (S:=G.records) hq
  have hE : edgeSet q.toFinset=G.edges := hset ▸ edgeSet_records G
  have obs (e) (he : e ∈ G.edges) : observedWeight q e=G.w e := by
    let x : Record n := ⟨e,G.w e,G.positive e he⟩
    have hx : x ∈ G.records := (G.mem_records x).mpr ⟨he,rfl⟩
    unfold observedWeight
    rw [hset,sum_eq_single x]
    · simp [x]
    · intro y hy hn
      have hne : y.edge≠e := fun eq => hn (record_injective G hy hx eq)
      simp [hne]
    · intro nh; exact (nh hx).elim
  have hweights (M) (sub : M ⊆ G.edges) : weight (observedWeight q) M=weight G.w M :=
    sum_congr rfl (fun e he => obs e (sub he))
  have feasible := (optimumMatching_spec (edgeSet q.toFinset) (observedWeight q)).1
  change Feasible (edgeSet q.toFinset) (fromBuffer q) at feasible
  rw [hE] at feasible
  have hP := (optimumMatching_spec G.edges G.w).1
  have left := (optimumMatching_spec G.edges G.w).2 _ feasible
  have right := (optimumMatching_spec (edgeSet q.toFinset) (observedWeight q)).2
    (optimumMatching G.edges G.w) (hE ▸ hP)
  change weight (observedWeight q) (optimumMatching G.edges G.w) ≤ weight (observedWeight q) (fromBuffer q) at right
  rw [hweights _ hP.1,hweights _ feasible.1] at right
  exact ⟨feasible,le_antisymm left right⟩

private theorem fail_exact (G : GraphInput n) (q : List (Record n)) (hq : q ∈ G.orders)
    (s : ℝ) (le : s ≤ (optimumWeight G.edges G.w:ℝ)) :
    fail (PMF.pure (fromBuffer q)) G.edges G.w s=0 := by
  obtain ⟨hf,eq⟩ := buffer_optimal G q hq
  unfold fail
  apply sum_eq_zero
  intro M _
  by_cases h : M=fromBuffer q
  · subst M
    rw [if_pos ⟨hf,by rwa [eq]⟩,mul_zero]
  · simp [PMF.pure_apply,h]

/-- Output law at EOF. Larger unfinished lengths are ignored. For a completed
copy only the order prefix it has actually read enters its output law. -/
noncomputable def eofKernel (factor : ℝ) (hf : 1 < factor) (quota : ℕ)
    (A : ℕ → OnePass n) (q : List (Record n)) : PMF (Finset (Edge n)) :=
  if q.length ≤ quota then PMF.pure (fromBuffer q)
  else let N := chosen factor hf q.length; kernel (A N) (q.take N)

noncomputable def quota (n : ℕ) (η W δ : ℝ) : ℕ := 2*n*⌈(W/η)*Real.log (1/δ)⌉₊

/-- Fix a graph with original edge weights in [1,W], and a family of
known-length machines which, after both bounded-weight recovery factors, can
fail with probability at most δ₀ on every possible prefix input. The actual
unknown-length wrapper on this graph fails with probability at most δ₀+δ₁.
The statement includes an empty stream and every low-optimum input. -/
theorem bounded_weight_unknown_length (G : GraphInput n) (η W δ₀ δ₁ : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) (hW : 1 ≤ W) (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 < δ₁)
    (unit : ∀ e ∈ G.edges, 1 ≤ G.w e) (cap : ∀ e ∈ G.edges, (G.w e:ℝ) ≤ W)
    (A : ℕ → OnePass n)
    (fixed : ∀ (G' : GraphInput n), G'.records ⊆ G.records → G'.w=G.w →
      (∑ q ∈ G'.orders, (G'.uniformOrder q).toReal *
        fail (kernel (A G'.edges.card) q) G'.edges G'.w ((1-η)^2*(optimumWeight G'.edges G'.w:ℝ))) ≤ δ₀) :
    let factor := 1+η/W
    let hf : 1 < factor := by
      have h : 0 < W := by linarith
      dsimp only [factor]; linarith [div_pos hη h]
    (∑ q ∈ G.orders, (G.uniformOrder q).toReal * fail (eofKernel factor hf (quota n η W δ₁) A q)
      G.edges G.w ((1-5*η)*(optimumWeight G.edges G.w:ℝ))) ≤ δ₀+δ₁ := by
  classical
  let factor := 1+η/W
  have Wp : 0 < W := by linarith
  have hf : 1 < factor := by dsimp [factor]; linarith [div_pos hη Wp]
  let B := quota n η W δ₁
  let ω := (optimumWeight G.edges G.w:ℝ)
  let target := (1-5*η)*ω
  change (∑ q ∈ G.orders, (G.uniformOrder q).toReal*fail (eofKernel factor hf B A q) G.edges G.w target) ≤ _
  have len (q) (hq : q ∈ G.orders) : q.length=G.edges.card :=
    (order_length (S:=G.records) hq).trans (records_card G)
  by_cases small : G.edges.card ≤ B
  · have hp : 0 ≤ ω := by
      let P := optimumMatching G.edges G.w
      have hP := (optimumMatching_spec G.edges G.w).1
      have hw : (0:ℚ) ≤ weight G.w P := sum_nonneg (fun e he => (G.positive e (hP.1 he)).le)
      change 0 ≤ (weight G.w P:ℝ)
      exact_mod_cast hw
    have good : target ≤ ω := by dsimp only [target]; linarith only [mul_nonneg hη.le hp]
    have hz := sum_eq_zero (s:=G.orders) (fun q hq =>
      show (G.uniformOrder q).toReal*fail (eofKernel factor hf B A q) G.edges G.w target=0 by
        rw [eofKernel,if_pos ((len q hq).trans_le small),fail_exact G q hq target good,mul_zero])
    rw [hz]; linarith
  · have hnon : 0 < G.edges.card := Nat.zero_lt_of_lt (lt_of_not_ge small)
    let N := chosen factor hf G.edges.card
    have on (q) (hq : q ∈ G.orders) : eofKernel factor hf B A q=kernel (A N) (q.take N) := by
      simp only [eofKernel,len q hq,if_neg small,N]
    rw [sum_congr rfl (fun q hq => congrArg (fun μ => (G.uniformOrder q).toReal*fail μ G.edges G.w target) (on q hq)),
      input_order_mean]
    have bound := prefix_selected_bound G η W δ₀ hη hη' hW hδ₀ hnon cap A (by
      intro S valid
      let G' := restrict G S valid
      have eq := records_restrict G S valid
      have actual : G'.records ⊆ G.records := by change (restrict G S valid).records ⊆ _; rwa [eq]
      have h := fixed G' actual rfl
      rw [input_order_mean] at h
      have hc : G'.edges.card=S.card := (records_card G').symm.trans (congrArg Finset.card eq)
      change orderMean G'.records (fun q => fail (kernel (A G'.edges.card) q) (edgeSet S) G.w _) ≤ _ at h
      rw [hc,show G'.records=S from eq] at h
      exact h)
    change orderMean G.records (fun q => fail (kernel (A N) (q.take N)) G.edges G.w target) ≤ _ at bound
    apply bound.trans
    apply add_le_add (le_refl _)
    rw [← Real.exp_log hδ₁]
    apply Real.exp_le_exp.mpr
    have big : (2*n:ℝ)*⌈(W/η)*Real.log (1/δ₁)⌉₊ < G.edges.card := by
      exact_mod_cast (lt_of_not_ge small : B < G.edges.card)
    have hbuf := weight_buffer G unit
    have hceil := Nat.le_ceil ((W/η)*Real.log (1/δ₁))
    have hcut : (W/η)*Real.log (1/δ₁) ≤ ω := by
      by_contra! lo
      have err := mul_le_mul_of_nonneg_left (lo.le.trans hceil) (show 0 ≤ 2*(n:ℝ) by positivity)
      change (G.edges.card:ℝ) ≤ 2*n*ω at hbuf
      linarith only [err,big,hbuf]
    rw [Real.log_div one_ne_zero hδ₁.ne',Real.log_one,zero_sub] at hcut
    rw [neg_le]
    apply (le_div_iff₀ Wp).mpr
    have mul := mul_le_mul_of_nonneg_left hcut hη.le
    have e : η*(W/η * -Real.log δ₁) = -Real.log δ₁*W := by field_simp
    rw [e] at mul
    change -Real.log δ₁ * W ≤ η*ω
    exact mul

end MatchingPTAS.UnknownLength
