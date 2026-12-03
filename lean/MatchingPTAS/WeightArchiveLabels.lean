import MatchingPTAS.WeightLabelInterface
import MatchingPTAS.WeightSparseBank
import MatchingPTAS.ResourceBankEOF

/-! The concrete archive and the unknown-length wrapper can both supply
selected records from their existing buffers, without a dictionary
for the weights of unretained input edges. -/
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength Resources PrefixOrders
variable {n : ℕ}

noncomputable def labeledArchive {k cap : ℕ} (select : Bank n k cap → Fin k → Record n → Bool)
    (units : Record n → ℕ) (L W : ℕ) : Labeled n where
  core := archiveMachine select units L W
  finish := fun s => PMF.pure (selectedRecords s (finishBank s units L W))
  projects := by
    intro s
    have hf : Feasible (retainedGraph s) (finishBank s units L W) := by
      apply (decode_complete (retainedGraph s) ∅ (retainedWeight s units) L 0
        (fun M _ gap => by
          have pos : (0:ℝ) ≤ (Improvement.value (retainedWeight s units) M:ℝ) := by positivity
          simp only [Improvement.value,Finset.sum_empty,Nat.cast_zero,add_zero] at gap
          exact (not_lt_of_ge pos gap).elim) (W*n) ∅
        ⟨empty_subset _,by intro v e he; simp at he⟩ (by simp [Improvement.value]) (by norm_num)).1
    rw [PMF.pure_map]
    exact congrArg PMF.pure (selectedRecords_spec s _ hf.1).2
  retained := by
    intro G q hq S hS
    change S ∈ (((archiveMachine select units L W).read (PMF.pure (emptyBank n k cap)) q).bind _).support at hS
    rw [machine_read] at hS
    change S ∈ ((PMF.pure (q.foldl (bankWrite select) (emptyBank n k cap))).bind
      (fun s : Bank n k cap => PMF.pure (selectedRecords s (finishBank s units L W)))).support at hS
    rw [PMF.pure_bind] at hS
    simp only [PMF.support_pure,Set.mem_singleton_iff] at hS
    subst S
    rw [←(order_set (S:=G.records) hq)]
    exact selectedRecords_provenance select q _

noncomputable def bufferedLabels (q : List (Record n)) := q.toFinset.filter (fun x => x.edge ∈ fromBuffer q)
theorem buffered_projection (q : List (Record n)) : edgeSet (bufferedLabels q)=fromBuffer q := by
  classical
  have sub := (optimumMatching_spec (edgeSet q.toFinset) (observedWeight q)).1.1
  ext e;constructor
  · intro he;obtain ⟨x,hx,rfl⟩ := mem_image.mp he;exact (mem_filter.mp hx).2
  · intro he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub he)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,rfl⟩

noncomputable def labeledBank {d : ℕ} (A : Fin d → Labeled n) (N : Fin d → ℕ)
    (pick : ℕ → Fin d) (cap : ℕ) : Labeled n where
  core := bankMachine (fun i => (A i).core) N pick cap
  finish := fun s => if s.count ≤ cap then PMF.pure (bufferedLabels s.buf)
    else (A (pick s.count)).finish (s.branch (pick s.count))
  projects := by
    intro s
    change (if s.count ≤ cap then PMF.pure _ else _).map edgeSet = if s.count ≤ cap then _ else _
    split_ifs with h <;> simp only [PMF.pure_map,buffered_projection,Labeled.projects]
  retained := by
    intro G q hq P hP
    let E := fun i => (A i).core
    let i := pick q.length
    let obs (k : ℕ) (buf : List (Record n)) (x : (E i).State) :=
      if k ≤ cap then PMF.pure (bufferedLabels buf) else (A i).finish x
    have law : ∀ s ∈ (bankRead E N cap q).support,
        (if s.count ≤ cap then PMF.pure (bufferedLabels s.buf) else (A (pick s.count)).finish (s.branch (pick s.count))) =
          obs s.count s.buf (s.branch i) := by
      intro s hs
      dsimp only [obs,i]; rw [(bank_shape E N cap q s hs).1]
    change P ∈ ((bankRead E N cap q).bind (fun s : BankState E => if s.count ≤ cap then PMF.pure (bufferedLabels s.buf)
      else (A (pick s.count)).finish (s.branch (pick s.count)))).support at hP
    rw [WeightSparseBank.on_support_public _ _ _ law,bank_coordinate E N cap q i obs] at hP
    have source (x : Record n) (hx : x ∈ q) : x ∈ G.records := (order_set (S:=G.records) hq) ▸ List.mem_toFinset.mpr hx
    by_cases short : q.length ≤ cap
    · simp only [obs,if_pos short,List.take_of_length_le short,PMF.bind_const,PMF.support_pure,Set.mem_singleton_iff] at hP
      rw [hP];exact fun x hx => source x (List.mem_toFinset.mp (mem_filter.mp hx).1)
    · simp only [obs,if_neg short] at hP
      let p := q.take (N i)
      have sub : p.toFinset ⊆ G.records := fun x hx => source x (List.mem_of_mem_take (List.mem_toFinset.mp hx))
      let B := restrict G p.toFinset sub
      have hB : p ∈ B.orders := by
        apply order_of (List.Nodup.sublist (List.take_sublist _ _) (order_nodup (S:=G.records) hq))
        rw [records_restrict]
      have good := (A i).retained B p hB P hP
      rw [records_restrict] at good
      exact good.trans sub

noncomputable def labeledUnknown (A : ℕ → Labeled n) (factor : ℝ) (hf : 1<factor) (cap : ℕ) : Labeled n :=
  let N := fun i : Fin (bankSize n factor) => LengthGrid.lengthAt factor i.val
  labeledBank (fun i => A (N i)) N (selectedIndex n factor hf) cap

theorem labeledUnknown_core (A : ℕ → Labeled n) (factor : ℝ) (hf : 1<factor) (cap : ℕ) :
    (labeledUnknown A factor hf cap).core=UnknownLength.machine n factor hf cap (fun N => (A N).core) := rfl

end MatchingPTAS.WeightBlocks
