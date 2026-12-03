import MatchingPTAS.WeightBlockMachine

/-! Projection onto a fixed finally live key, a union bound over the
deterministic set of live keys, and the actual original-weight output law. -/
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength PrefixOrders
open scoped ENNReal Classical
variable {n b : ℕ}

private theorem order_bind_atom {γ : Type} (G : GraphInput n) (f : List (Record n) → PMF γ) (x : γ) :
    ((G.uniformOrder.bind f) x).toReal = orderMean G.records (fun q => (f q x).toReal) := by
  rw [PMF.bind_apply,tsum_eq_sum (s:=G.orders) (fun q hq => show G.uniformOrder q*f q x=0 by
      rw [(G.uniformOrder.apply_eq_zero_iff q).mpr (fun hs => hq
        ((G.mem_orders q).mpr ((G.uniformOrder_support q).mp hs))),zero_mul])]
  rw [ENNReal.toReal_sum (fun q _ => ENNReal.mul_ne_top (G.uniformOrder.apply_ne_top q) ((f q).apply_ne_top x))]
  simp only [ENNReal.toReal_mul]
  exact input_order_mean G _

/-- This is equality of the entire output distributions, rather than only
their success indicators. Other live copies may receive correlated orders. -/
theorem packet_marginal (G : GraphInput n) (A : Labeled n) (k : Key b) (hk : k ∈ live G b) :
    ((packets G b A).map (fun u => lookup u k))=labeledOutput A (input G b k.1 k.2) := by
  unfold packets labeledOutput
  rw [PMF.map_bind]
  have h (q : List (Record n)) (hq : q ∈ G.uniformOrder.support) :
      ((reports A q).map (fun u => lookup u k))=
        labeledKernel A ((q.filter (fun x => accepts b k.1 k.2 x.weight)).map (reweight b k.1 k.2)) := by
    apply full_kernel
    rwa [keys_eq G q ((G.mem_orders q).mpr ((G.uniformOrder_support q).mp hq))]
  rw [WeightSparseBank.on_support_public _ _ _ h]
  ext S
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [order_bind_atom,order_bind_atom]
  exact stream_law G b k.1 k.2 (fun q => (labeledKernel A q S).toReal)

/-- Every edge returned by a supported run is traced to a particular
returned block record and to its unique physical input record. This
provenance holds even on the approximation failure event. -/
theorem physical_witness (G : GraphInput n) (hb : 1<b) (A : Labeled n)
    (u : Packet b n) (hu : u ∈ (packets G b A).support) (e : Edge n) (he : e ∈ render hb u) :
    ∃ k ∈ live G b, ∃ x ∈ lookup u k, ∃ y ∈ G.records,
      y.edge=e ∧ reweight b k.1 k.2 y=x := by
  let S := offered hb u.keys (lookup u)
  let cs := choices u.keys (lookup u)
  have choice := (WeightDecoded.heaviest_spec (WeightDecoded.lower S) cs).1
  let D := render hb u
  change D ∈ ∅::cs at choice
  obtain emp | mem := List.mem_cons.mp choice
  · change e ∈ D at he; rw [emp] at he; simp at he
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp mem
    change e ∈ D at he
    rw [←hi] at he
    have stored := WeightMerge.greedy_sub WeightModel.ends (edgeList u.keys (lookup u) i) he
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp stored)
    obtain ⟨k,hk,_,x,hx,tag⟩ := (tag_mem _ _ _ _).mp hp
    have liveK : k ∈ live G b := (packet_keys G A u hu) ▸ hk
    have laws := packet_marginal G A k liveK
    have sup : lookup u k ∈ (labeledOutput A (input G b k.1 k.2)).support :=
      laws ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨u,hu,rfl⟩
    have provenance := output_retained A (input G b k.1 k.2) _ sup hx
    rw [input_records] at provenance
    obtain ⟨y,hy,ey⟩ := mem_image.mp provenance
    have edge := congrArg Record.edge ey
    exact ⟨k,liveK,x,hx,y,(mem_filter.mp hy).1,edge.trans ((congrArg Prod.fst tag).trans eq),ey⟩

private theorem finite_mass {γ : Type} (p : PMF γ) (E : Set γ) : p.toOuterMeasure E ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]; exact p.tsum_coe_indicator_ne_top E

private theorem mass_partition {γ : Type} (p : PMF γ) (E : Set γ) :
    (p.toOuterMeasure E).toReal + (p.toOuterMeasure Eᶜ).toReal=1 := by
  rw [←ENNReal.toReal_add (finite_mass _ _) (finite_mass _ _),PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,
    ←ENNReal.tsum_add]
  have each (x) : E.indicator (⇑p) x+Eᶜ.indicator (⇑p) x=p x := by
    by_cases h : x ∈ E <;> simp [h]
  simp only [each,p.tsum_coe,ENNReal.toReal_one]

theorem label_confidence (A : Labeled n) (G : GraphInput n) (η δ : ℝ)
    (fixed : 1-δ ≤ (A.core.successProbability G η).toReal) :
    ((labeledOutput A G).toOuterMeasure {S | ¬labelGood G η S}).toReal ≤ δ := by
  let p := labeledOutput A G
  let E : Set (Finset (Record n)) := {S | G.good η (edgeSet S)}
  have mass : p.toOuterMeasure E=A.core.successProbability G η := by
    change p.toOuterMeasure E=(A.core.output G).toOuterMeasure _
    rw [←output_projects,PMF.toOuterMeasure_map_apply]
    rfl
  have relation : p.toOuterMeasure {S | ¬labelGood G η S} ≤ p.toOuterMeasure Eᶜ := by
    apply p.toOuterMeasure_mono
    intro S h hgood
    exact h.1 ⟨output_retained A G S h.2,hgood⟩
  have pair := mass_partition p E
  rw [mass] at pair
  have bound := ENNReal.toReal_mono (finite_mass _ _) relation
  linarith only [fixed,pair,bound]

/-- The number of relevant failure events scales with the live block count
even when the numerical weight range is arbitrarily large. -/
theorem arbitrary_weight_success_subgraphs (A : Labeled n) (G : GraphInput n) (hb : 20 ≤ b) (hn : 0<n)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (fixed : ∀ (B : GraphInput n), B.edges⊆G.edges → (∀ e ∈ B.edges, ∃ z : ℕ, B.w e=z ∧ 1≤z ∧ z≤b^b) →
      1-δ ≤ (A.core.successProbability B (5/(b:ℝ))).toReal) :
    1-(b*(b+Nat.log b n+1):ℕ)*δ ≤ ((machine b (by omega) A).successProbability G (11/(b:ℝ))).toReal := by
  classical
  have hb1 : 1 < b := by omega
  let μ := packets G b A
  let K := live G b
  let E : Set (Packet b n) := {u | G.good (11/(b:ℝ)) (render hb1 u)}
  let Bad (k : Key b) : Set (Packet b n) := {u | ¬labelGood (input G b k.1 k.2) (5/(b:ℝ)) (lookup u k)}
  have one (k : Key b) (hk : k ∈ K) : (μ.toOuterMeasure (Bad k)).toReal ≤ δ := by
    let B := input G b k.1 k.2
    have ok := fixed B (filter_subset _ _) (fun e he => by
      obtain ⟨hlo,hhi,_⟩ := integer_bounds G hb1 k.1 k.2 e he
      exact ⟨units b k.1 k.2 (G.w e),rfl,by omega,hhi.le⟩)
    have h := label_confidence A B (5/(b:ℝ)) δ ok
    rw [←packet_marginal G A k hk,PMF.toOuterMeasure_map_apply] at h
    exact h
  have cover : μ.toOuterMeasure Eᶜ ≤ μ.toOuterMeasure (⋃ k ∈ K, Bad k) := by
    apply μ.toOuterMeasure_mono
    intro u hu
    by_contra outside
    have hg (k : Key b) (hk : k ∈ K) : labelGood (input G b k.1 k.2) (5/(b:ℝ)) (lookup u k) := by
      by_contra no
      exact outside (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk,no⟩⟩)
    have keys := packet_keys G A u hu.2
    have hh := all_good G hb hn (lookup u) hg
    exact hu.1 (by simpa only [E,Set.mem_ofPred_eq,render,keys] using hh)
  have add := cover.trans (MeasureTheory.measure_biUnion_finset_le K Bad)
  have finite : (∑ k ∈ K, μ.toOuterMeasure (Bad k)) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => finite_mass _ _)
  have realSum := ENNReal.toReal_mono finite add
  rw [ENNReal.toReal_sum (fun _ _ => finite_mass _ _)] at realSum
  have hbad := realSum.trans (sum_le_sum one)
  simp only [sum_const,nsmul_eq_mul] at hbad
  have result := mass_partition μ E
  have count : (K.card:ℝ) ≤ (b*(b+Nat.log b n+1):ℕ) := by exact_mod_cast live_count G hn hb1
  have hbound := hbad.trans (mul_le_mul_of_nonneg_right count hδ)
  unfold OnePass.successProbability
  rw [machine_output,PMF.toOuterMeasure_map_apply]
  change 1-_ ≤ (μ.toOuterMeasure E).toReal
  linarith only [result,hbound]

theorem arbitrary_weight_success (A : Labeled n) (G : GraphInput n) (hb : 20 ≤ b) (hn : 0<n)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (fixed : ∀ (B : GraphInput n), (∀ e ∈ B.edges, ∃ z : ℕ, B.w e=z ∧ 1≤z ∧ z≤b^b) →
      1-δ ≤ (A.core.successProbability B (5/(b:ℝ))).toReal) :
    1-(b*(b+Nat.log b n+1):ℕ)*δ ≤ ((machine b (by omega) A).successProbability G (11/(b:ℝ))).toReal := by
  exact arbitrary_weight_success_subgraphs A G hb hn δ hδ (fun B _=>fixed B)

/-- At n=0 the only possible output is the empty matching. -/
theorem arbitrary_weight_subgraphs (A : Labeled n) (G : GraphInput n) (hb : 20 ≤ b)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (fixed : ∀ (B : GraphInput n), B.edges⊆G.edges → (∀ e ∈ B.edges, ∃ z : ℕ, B.w e=z ∧ 1≤z ∧ z≤b^b) →
      1-δ ≤ (A.core.successProbability B (5/(b:ℝ))).toReal) :
    1-(b*(b+Nat.log b n+1):ℕ)*δ ≤ ((machine b (by omega) A).successProbability G (11/(b:ℝ))).toReal := by
  by_cases hn : 0 < n
  · exact arbitrary_weight_success_subgraphs A G hb hn δ hδ fixed
  · have n0 : n=0 := by omega
    subst n
    have empty (S : Finset (Edge 0)) : S=∅ := eq_empty_iff_forall_notMem.mpr (fun e => Fin.elim0 e.lo)
    have good (M : Finset (Edge 0)) : G.good (11/(b:ℝ)) M := by
      rw [empty M]; refine ⟨⟨empty_subset _,by intro v; exact Fin.elim0 v⟩,?_⟩
      simp [optimumWeight,empty (optimumMatching G.edges G.w),weight]
    unfold OnePass.successProbability
    have eq : ((machine b (by omega) A).output G).toOuterMeasure {M | G.good (11/(b:ℝ)) M}=1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ {M | G.good (11/(b:ℝ)) M}).mpr (fun M _ => good M)
    rw [eq,ENNReal.toReal_one]
    linarith only [mul_nonneg (by positivity : 0 ≤ ((b*(b+Nat.log b 0+1):ℕ):ℝ)) hδ]

theorem arbitrary_weight_all_vertices (A : Labeled n) (G : GraphInput n) (hb : 20 ≤ b)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (fixed : ∀ (B : GraphInput n), (∀ e ∈ B.edges, ∃ z : ℕ, B.w e=z ∧ 1≤z ∧ z≤b^b) →
      1-δ ≤ (A.core.successProbability B (5/(b:ℝ))).toReal) :
    1-(b*(b+Nat.log b n+1):ℕ)*δ ≤ ((machine b (by omega) A).successProbability G (11/(b:ℝ))).toReal := by
  exact arbitrary_weight_subgraphs A G hb δ hδ (fun B _=>fixed B)

end MatchingPTAS.WeightBlocks
