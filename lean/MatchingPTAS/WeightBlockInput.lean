import MatchingPTAS.WeightSubsequence
import MatchingPTAS.WeightAssembly

/-! The actual bounded positive integer input for a retained weight band.
A physical record decides its own band and is reweighted before it reaches
the bounded-weight machine. -/
namespace MatchingPTAS.WeightBlocks
open Finset PrefixOrders WeightAssembly
variable {n : ℕ}

noncomputable def scale (b : ℕ) (i j : ℤ) : ℝ := (b:ℝ)^(i+(b:ℤ)*j+1)
noncomputable def units (b : ℕ) (i j : ℤ) (x : ℚ) : ℕ :=
  max 1 ⌊(b:ℝ)*(x:ℝ)/scale b i j⌋₊
def accepts (b : ℕ) (i j : ℤ) (x : ℚ) : Bool :=
  @decide (WeightClasses.kept b i (Int.log b x) ∧ WeightClasses.block b i (Int.log b x)=j) (by unfold WeightClasses.kept; infer_instance)
theorem accepts_spec (b : ℕ) (i j : ℤ) (x : ℚ) : accepts b i j x ↔
    WeightClasses.kept b i (Int.log b x) ∧ WeightClasses.block b i (Int.log b x)=j := by
  simp only [accepts,decide_eq_true_eq]

private theorem record_ext {x y : Record n} (he : x.edge=y.edge) (hw : x.weight=y.weight) : x=y := by
  cases x; cases y; cases he; cases hw; rfl

noncomputable def reweight (b : ℕ) (i j : ℤ) (x : Record n) : Record n :=
  ⟨x.edge,((units b i j x.weight):ℚ),by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

noncomputable def input (G : GraphInput n) (b : ℕ) (i j : ℤ) : GraphInput n :=
  ⟨G.edges.filter (fun e => accepts b i j (G.w e)),
    fun e => ((units b i j (G.w e)):ℚ),
    fun _ _ => by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

theorem input_records (G : GraphInput n) (b : ℕ) (i j : ℤ) :
    (input G b i j).records=(G.records.filter (fun x => accepts b i j x.weight)).image (reweight b i j) := by
  classical
  ext x
  rw [(input G b i j).mem_records,mem_image]
  constructor
  · rintro ⟨he,hw⟩
    obtain ⟨hg,ha⟩ := mem_filter.mp he
    let y : Record n := ⟨x.edge,G.w x.edge,G.positive x.edge hg⟩
    refine ⟨y,mem_filter.mpr ⟨(G.mem_records y).mpr ⟨hg,rfl⟩,ha⟩,?_⟩
    exact record_ext rfl hw.symm
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    obtain ⟨hg,hw⟩ := (G.mem_records y).mp hy
    exact ⟨mem_filter.mpr ⟨hg,hw ▸ ha⟩,congrArg (fun v : ℚ => (units b i j v:ℚ)) hw⟩

theorem integer_bounds (G : GraphInput n) {b : ℕ} (hb : 1 < b) (i j : ℤ) (e : Edge n)
    (he : e ∈ (input G b i j).edges) :
    b ≤ units b i j (G.w e) ∧ units b i j (G.w e)<b^b ∧
      rounded b i G.w e=(units b i j (G.w e):ℝ)*scale b i j/b := by
  obtain ⟨hG,hacc⟩ := mem_filter.mp he
  have h := (accepts_spec _ _ _ _).mp hacc
  obtain ⟨hk,id⟩ := h
  have hw : 0 < (G.w e:ℝ) := by exact_mod_cast G.positive e hG
  rw [←WeightModel.rat_log_cast hb] at hk
  have range := WeightClasses.real_block_range hb i hw hk
  rw [WeightModel.rat_log_cast hb,id] at range
  have ha : 0 < scale b i j := zpow_pos (by exact_mod_cast (show 0<b by omega)) _
  have floor := (WeightClasses.floor_rounding hb ha range.1 range.2).1
  have hp : 1 ≤ ⌊(b:ℝ)*(G.w e:ℝ)/scale b i j⌋₊ := (by omega : 1 ≤ b).trans floor.1
  have id' : WeightModel.blockId b i G.w e=j := id
  have eq : units b i j (G.w e)=⌊(b:ℝ)*(G.w e:ℝ)/scale b i j⌋₊ := max_eq_right hp
  rw [eq]
  exact ⟨floor.1,floor.2,by simp only [rounded,id',scale]⟩

theorem stream_law (G : GraphInput n) (b : ℕ) (i j : ℤ) (f : List (Record n) → ℝ) :
    orderMean G.records (fun q => f ((q.filter (fun x => accepts b i j x.weight)).map (reweight b i j)))=
      orderMean (input G b i j).records f := by
  classical
  rw [WeightSubsequence.filter_mean G.records (fun x => accepts b i j x.weight) (fun p => f (p.map (reweight b i j))),input_records]
  apply WeightSubsequence.map_mean
  intro x hx y hy h
  have same := congrArg Record.edge h
  exact UnknownLength.record_injective G (mem_filter.mp hx).1 (mem_filter.mp hy).1 same

end MatchingPTAS.WeightBlocks
