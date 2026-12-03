import MatchingPTAS.WeightArchiveLabels
import MatchingPTAS.WeightDecoded
import MatchingPTAS.UnknownLengthGuarantee

/-! A polynomial-time small-input branch. Its bounded local decoder runs
only on the physical input held in the capped buffer, returns labeled
records, and has the same confidence bound as the exact analysis branch. -/
namespace MatchingPTAS.WeightBlocks
open scoped ENNReal
open Finset UnknownLength Resources PrefixOrders
variable {n : ℕ}

noncomputable def bufferUnits (q : List (Record n)) (e : Edge n) := ⌊WeightDecoded.lower q.toFinset e⌋₊
noncomputable def bufferAnswer (L W : ℕ) (q : List (Record n)) :=
  Resources.decode (edgeSet q.toFinset) (bufferUnits q) L (W*n) ∅
noncomputable def bufferRecords (L W : ℕ) (q : List (Record n)) :=
  q.toFinset.filter (fun x => x.edge ∈ bufferAnswer L W q)

theorem buffer_feasible (L W : ℕ) (q : List (Record n)) : Feasible (edgeSet q.toFinset) (bufferAnswer L W q) := by
  let w := bufferUnits q
  let E := edgeSet q.toFinset
  exact (decode_complete E ∅ w L 0
    (fun M _ gap => by
      have pos : (0:ℝ)≤(Improvement.value w M:ℝ) := by positivity
      simp only [Improvement.value,sum_empty,Nat.cast_zero,add_zero] at gap
      exact (not_lt_of_ge pos gap).elim) (W*n) ∅
    ⟨empty_subset _,by intro v e he; simp at he⟩ (by simp [Improvement.value]) (by norm_num)).1

theorem buffer_records_project (L W : ℕ) (q : List (Record n)) :
    edgeSet (bufferRecords L W q)=bufferAnswer L W q := by
  ext e;constructor
  · intro h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h;exact (mem_filter.mp hx).2
  · intro h; obtain ⟨x,hx,rfl⟩ := mem_image.mp ((buffer_feasible L W q).1 h)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩

theorem buffer_correct (accuracy : ℝ) (hε : 0<accuracy) (W : ℕ) (hW : 0<W) :
    ∃ L : ℕ, ∀ {n} (G : GraphInput n) (q : List (Record n)) (_ : q ∈ G.orders),
      (∀ e ∈ G.edges, ∃ z : ℕ, G.w e=z ∧ 1≤z ∧ z≤W) → G.good accuracy (bufferAnswer L W q) := by
  obtain ⟨L,hL⟩ := bounded_decoder accuracy hε W hW
  refine ⟨L,?_⟩
  intro n G q hq weights
  have records : q.toFinset=G.records := order_set hq
  have edges : edgeSet q.toFinset=G.edges := by rw [records,edgeSet_records]
  have actual (e) (he : e ∈ G.edges) : WeightDecoded.lower q.toFinset e=G.w e := by
    let x : Record n := ⟨e,G.w e,G.positive e he⟩
    have hx : x ∈ q.toFinset := records ▸ (G.mem_records x).mpr ⟨he,rfl⟩
    exact le_antisymm (WeightDecoded.lower_le q.toFinset G.w
      (fun y hy => ((G.mem_records y).mp (records ▸ hy)).2.le) e (edges ▸ he)) (WeightDecoded.le_lower _ x hx)
  have units (e) (he : e ∈ G.edges) : (bufferUnits q e:ℚ)=G.w e ∧ 1≤bufferUnits q e ∧ bufferUnits q e≤W := by
    obtain ⟨z,eq,hz,cap⟩ := weights e he
    simpa only [bufferUnits,actual e he,eq,Nat.floor_natCast] using (show (z:ℚ)=z ∧ 1≤z ∧ z≤W from ⟨rfl,hz,cap⟩)
  have solve := hL n (edgeSet q.toFinset) (bufferUnits q) (fun e he => (units e (edges ▸ he)).2)
  let P := optimumMatching G.edges G.w
  have hp := (optimumMatching_spec G.edges G.w).1
  have bound := solve.2 P (edges ▸ hp)
  have cast (M : Finset (Edge n)) (sub : M ⊆ G.edges) : (Improvement.value (bufferUnits q) M:ℝ)=(weight G.w M:ℝ) := by
    change ((∑ e ∈ M,bufferUnits q e : ℕ):ℝ)=((∑ e ∈ M,G.w e:ℚ):ℝ)
    push_cast
    apply sum_congr rfl; intro e he
    have h := congrArg (fun a : ℚ => (a:ℝ)) (units e (sub he)).1
    simpa using h
  have out : Feasible G.edges (bufferAnswer L W q) := edges ▸ solve.1
  refine ⟨out,?_⟩
  change (1-accuracy)*(Improvement.value (bufferUnits q) P:ℝ) ≤ (Improvement.value (bufferUnits q) (bufferAnswer L W q):ℝ) at bound
  rw [cast P hp.1,cast _ out.1] at bound
  exact bound

noncomputable def polyBank {d : ℕ} (A : Fin d → Labeled n) (N : Fin d → ℕ)
    (pick : ℕ → Fin d) (cap L W : ℕ) : Labeled n :=
  let base := labeledBank A N pick cap
  let labels (s : BankState (fun i => (A i).core)) := if s.count ≤ cap then PMF.pure (bufferRecords L W s.buf)
    else (A (pick s.count)).finish (s.branch (pick s.count))
  { core := {base.core with finish := fun s => (labels s).map edgeSet},
    finish := labels,projects:=fun _ => rfl,
    retained := by
      intro G q hq P hP
      let E := fun i => (A i).core
      change P ∈ ((bankRead E N cap q).bind labels).support at hP
      obtain ⟨s,hs,hP⟩ := (PMF.mem_support_bind_iff _ _ _).mp hP
      obtain ⟨count,buf⟩ := bank_shape E N cap q s hs
      by_cases small : s.count ≤ cap
      · simp only [labels,if_pos small,PMF.support_pure,Set.mem_singleton_iff] at hP
        subst P
        have eq : s.buf=q := buf.trans (List.take_of_length_le (count ▸ small))
        rw [eq,←(order_set (S:=G.records) hq)]
        exact filter_subset _ _
      · have old : P ∈ (base.finish s).support := by
          change P ∈ (if s.count ≤ cap then PMF.pure _ else _).support
          simpa only [labels,if_neg small] using hP
        apply base.retained G q hq P
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨s,hs,old⟩ }

theorem poly_kernel {d : ℕ} (A : Fin d → Labeled n) (N : Fin d → ℕ)
    (pick : ℕ → Fin d) (cap L W : ℕ) (q : List (Record n)) :
    kernel (polyBank A N pick cap L W).core q = if q.length ≤ cap then PMF.pure (bufferAnswer L W q)
      else kernel (labeledBank A N pick cap).core q := by
  let E := fun i => (A i).core
  let base := (labeledBank A N pick cap)
  let old (s : BankState E) := base.core.finish s
  let fresh (s : BankState E) := (if s.count ≤ cap then PMF.pure (bufferRecords L W s.buf)
    else (A (pick s.count)).finish (s.branch (pick s.count))).map edgeSet
  change (bankRead E N cap q).bind fresh=if q.length ≤ cap then PMF.pure _ else (bankRead E N cap q).bind old
  by_cases small : q.length ≤ cap
  · rw [if_pos small,←PMF.bind_const (bankRead E N cap q) (PMF.pure _)]
    apply WeightSparseBank.on_support_public
    intro s hs
    obtain ⟨cnt,buf⟩ := bank_shape E N cap q s hs
    simp only [fresh,cnt,if_pos small,buf,List.take_of_length_le small,PMF.pure_map,buffer_records_project]
  · rw [if_neg small]
    apply WeightSparseBank.on_support_public
    intro s hs
    obtain ⟨cnt,_⟩ := bank_shape E N cap q s hs
    have no : ¬s.count≤cap := cnt ▸ small
    change (if s.count ≤ cap then PMF.pure _ else _).map edgeSet = if s.count ≤ cap then _ else _
    simp only [if_neg no,Labeled.projects]

noncomputable def polyUnknown (A : ℕ → Labeled n) (factor : ℝ) (hf : 1<factor) (cap L W : ℕ) :=
  let N := fun i : Fin (bankSize n factor) => LengthGrid.lengthAt factor i.val
  polyBank (fun i => A (N i)) N (selectedIndex n factor hf) cap L W

theorem poly_success (A : ℕ → Labeled n) (G : GraphInput n) (factor : ℝ) (hf : 1<factor)
    (cap L W : ℕ) (η : ℝ)
    (small_ok : ∀ q ∈ G.orders, G.good η (bufferAnswer L W q)) :
    ((labeledUnknown A factor hf cap).core.successProbability G η).toReal ≤
      ((polyUnknown A factor hf cap L W).core.successProbability G η).toReal := by
  let lhs := labeledUnknown A factor hf cap
  let rhs := polyUnknown A factor hf cap L W
  let N := fun i : Fin (bankSize n factor) => LengthGrid.lengthAt factor i.val
  let B := fun i => A (N i)
  have len (q) (hq : q ∈ G.orders) : q.length=G.edges.card :=
    (order_length (S:=G.records) hq).trans (records_card G)
  have law (q) := poly_kernel B N (selectedIndex n factor hf) cap L W q
  by_cases small : G.edges.card≤cap
  · have supported (M) (hm : M ∈ (rhs.core.output G).support) : G.good η M := by
      obtain ⟨q,hq,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
      have order := (G.mem_orders q).mpr ((G.uniformOrder_support _).mp hq)
      change M ∈ (kernel (polyBank B N (selectedIndex n factor hf) cap L W).core q).support at hm
      rw [law q,if_pos ((len q order).trans_le small),PMF.support_pure,Set.mem_singleton_iff] at hm
      exact hm ▸ small_ok q order
    have one := (PMF.toOuterMeasure_apply_eq_one_iff (rhs.core.output G) {M | G.good η M}).mpr supported
    change ((lhs.core.output G).toOuterMeasure _).toReal ≤ ((rhs.core.output G).toOuterMeasure _).toReal
    rw [one,ENNReal.toReal_one]
    apply (ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) _).trans_eq ENNReal.toReal_one
    rw [←(PMF.toOuterMeasure_apply_eq_one_iff (lhs.core.output G) Set.univ).mpr (Set.subset_univ _)]
    exact (lhs.core.output G).toOuterMeasure.mono (Set.subset_univ _)
  · have eq : rhs.core.output G=lhs.core.output G := by
      apply WeightSparseBank.on_support_public G.uniformOrder
      intro q hq
      have order := (G.mem_orders q).mpr ((G.uniformOrder_support _).mp hq)
      exact (law q).trans (if_neg ((len q order) ▸ small))
    change ((lhs.core.output G).toOuterMeasure _).toReal ≤ ((rhs.core.output G).toOuterMeasure _).toReal
    rw [eq]

end MatchingPTAS.WeightBlocks
