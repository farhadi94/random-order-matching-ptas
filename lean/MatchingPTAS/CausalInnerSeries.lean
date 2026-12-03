import MatchingPTAS.CausalCallProgress
import MatchingPTAS.CausalCallLayout
import MatchingPTAS.OuterCutProgress
import MatchingPTAS.ImprovementSeedRadius

/-! A complete inner iteration on a single final original-record bank.
Every sparse graph in the telescope is the prefix of that bank selected
by its tag indices. The free-vertex predicate is the checked local seed
predicate, and every new slot is an actual box in the bank. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength PriceRound Improvement OuterCut LocalPatterns EligibilityStability
open scoped Classical
variable {n k cap W : ℕ}

def prefixGraph (b : Vector (Box (Record n) cap) k) (c : ℕ) :=
  edgeSet (maskRows b (fun bits _=>beforeHit c bits)).toFinset

theorem prefix_subset (b : Vector (Box (Record n) cap) k) {c d : ℕ} (h : c≤d) : prefixGraph b c ⊆ prefixGraph b d := by
  apply image_mono
  intro x hx
  simp only [maskRows,List.mem_toFinset,List.mem_filter] at hx ⊢
  exact ⟨hx.1,before_mono c d h _ hx.2⟩

theorem prefix_kept (b : Vector (Box (Record n) cap) k) (c : ℕ) :
    prefixGraph b c⊆retainedGraph (bankOf b) := by
  intro e he
  obtain ⟨x,hx,rfl⟩:=mem_image.mp he
  have h : x∈sourceRows b := (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
  obtain ⟨j,hj⟩:=(sourceRows_iff _ _).mp h
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp ((retained_mem _ _).mpr ⟨j,hj⟩),rfl⟩)

theorem prefix_zero (b : Vector (Box (Record n) cap) k) : prefixGraph b 0=∅ := by
  ext;simp [prefixGraph,maskRows,beforeHit,edgeSet]

theorem slot_kept (b : Vector (Box (Record n) cap) k) (c : ℕ) (j : Fin k) (prior : j.val<c) :
    edgeSet b[j.val].rows.toFinset ⊆ prefixGraph b c := by
  apply image_mono
  intro x hx
  simp only [maskRows,List.mem_filter,List.mem_toFinset] at hx ⊢
  exact ⟨(sourceRows_iff _ _).mpr ⟨j,hx⟩,(before_iff _ _).mpr ⟨j,prior,by simp [knownTags,hx]⟩⟩

def seedRule (w : Edge n→ ℕ) (zs : List (Fin n→ Bool)) (L : ℕ) (χ : Fin n→ Bool)
    (v : Fin n) (B : Finset (Edge n)) := decide (v∈free (seedOutput B w L ∅ zs) χ)

theorem eligible_seed (H : Finset (Edge n)) (d L : ℕ) (w : Edge n→ ℕ)
    (zs : List (Fin n→ Bool)) (χ : Fin n→ Bool) :
    eligible (seedRule w zs L χ) H (zs.length*(L+1)+1) d=free (seedOutput (trim H d) w L ∅ zs) χ := by
  ext v
  simp only [eligible,mem_filter,mem_univ,true_and,seedRule,decide_eq_true_eq,free]
  constructor <;> intro h e he inc
  · exact h e ((seedOutput_view (trim H d) w zs L v e inc).mp he) inc
  · exact h e ((seedOutput_view (trim H d) w zs L v e inc).mpr he) inc

structure InnerSeries (n k cap W : ℕ) where
  boxes : Vector (Box (Record n) cap) k
  G : Finset (Edge n)
  source : retainedGraph (bankOf boxes)⊆G
  w : Edge n→ ℕ
  weights : ∀e∈G,1≤w e ∧ w e≤W
  start : ℕ
  offset : ℕ→ ℕ
  ordered : Monotone offset
  nested : start≤offset 0
  X : Finset (Fin n)
  d : ℕ
  L : ℕ
  zs : List (Fin n→ Bool)
  side : Fin n→ Bool
  early : ℕ→ Finset (Edge n)
  sample : ℕ→ Finset (Edge n)
  degree : ℕ→ ℕ

namespace InnerSeries
variable (s : InnerSeries n k cap W)
def H := prefixGraph s.boxes s.start
def K (i : ℕ) := prefixGraph s.boxes (s.offset i)
def J (i : ℕ) := (s.G \ s.K i) \ s.early i
def R := s.zs.length*(s.L+1)+1
def B := trim (clear s.X s.H) s.d
def seed := seedOutput s.B s.w s.L ∅ s.zs
def Z (i : ℕ) := removed (s.K i) (s.sample i) (s.degree i)

theorem H_sub (i : ℕ) : s.H ⊆ s.K i := prefix_subset s.boxes (s.nested.trans (s.ordered (Nat.zero_le i)))
theorem K_grow (i : ℕ) : s.K i ⊆ s.K (i+1) := prefix_subset _ (s.ordered (Nat.le_succ i))
theorem K_valid (i : ℕ) : s.K i ⊆ s.G := (prefix_kept _ _).trans s.source
theorem J_valid (i : ℕ) : s.J i⊆s.G := sdiff_subset.trans sdiff_subset
theorem apart (i : ℕ) : Disjoint (s.K i) (s.J i) := disjoint_left.mpr fun _ h h'=>((mem_sdiff.mp (mem_sdiff.mp h').1).2 h)

def data (pos : 0<W) (i : ℕ) : RoundData n :=
  realize s.G s.H (s.K i) (s.J i) (s.K (i+1)) s.X (s.Z i) s.R s.d
    (seedRule s.w s.zs s.L s.side) s.side s.w W pos s.weights (s.K_grow i) (s.K_valid _) (s.J_valid i) (s.apart i)

theorem freeMask (pos : 0<W) (i : ℕ) : (s.data pos i).F=free s.seed s.side :=
  eligible_seed (clear s.X s.H) s.d s.L s.w s.zs s.side

def eligibleSlot (pos : 0<W) (τ : ℝ) (i : ℕ) (p : Test W τ) (j : Fin k) :=
  s.boxes[j.val].rows.toFinset.filter (fun x=>x.edge∈(s.J i).filter (fun e=>publicTest (s.data pos i) τ p e))

end InnerSeries
end MatchingPTAS.CausalCall
