import MatchingPTAS.ImprovementSeedLocal
import MatchingPTAS.ImprovementSeedIteration
import MatchingPTAS.LocalSupport

/-! # The transcript of the local seed factors through a bounded graph view -/
noncomputable section
namespace MatchingPTAS.Improvement
open LocalPatterns
variable {n : ℕ}

/-- Two subgraphs give the same edge answers at vertices in the stated ambient ball. -/
def agreeAt (H : Finset (Edge n)) (root : Fin n) (r : ℕ) (A B : Finset (Edge n)) :=
  ∀ u ∈ ball H root r, ∀ e : Edge n, e.Incident u → (e ∈ A ↔ e ∈ B)

theorem agreeAt.shorten {H A B : Finset (Edge n)} {root : Fin n} {r t : ℕ}
    (h : agreeAt H root t A B) (le : r≤t) : agreeAt H root r A B :=
  fun u hu => h u (ball_grows H root le hu)

theorem explored_ambient {H E : Finset (Edge n)} {root v : Fin n} {r : ℕ}
    (sub : E ⊆ H) (hv : v ∈ ball H root r) (t : ℕ) :
    explored E v t ⊆ ball H root (r+t) := by
  induction t with
  | zero => exact Finset.singleton_subset_iff.mpr hv
  | succ t ih =>
    intro u hu
    obtain ⟨x,hx,hxu⟩ := Finset.mem_biUnion.mp hu
    apply (mem_ball_succ _ _ _ _).mpr
    rcases mem_closedNeighborhood.mp hxu with rfl | ⟨e,he,hex,heu⟩
    · exact .inl (ih hx)
    · exact .inr ⟨x,ih hx,e,sub he,hex,heu⟩

theorem explored_congr {H A B : Finset (Edge n)} {root v : Fin n} {r : ℕ}
    (sub : A ⊆ H) (hv : v ∈ ball H root r) (t : ℕ)
    (eq : agreeAt H root (r+t) A B) : explored A v t = explored B v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (eq.shorten (by omega))
    change (explored A v t).biUnion _ = (explored B v t).biUnion _
    rw [← prev]
    apply Finset.biUnion_congr rfl; intro u hu
    have loc := eq.shorten (by omega : r+t ≤ r+(t+1)) u (explored_ambient sub hv t hu)
    ext x; simp only [mem_closedNeighborhood]
    exact or_congr_right ⟨fun ⟨e,he,heu,hex⟩ => ⟨e,(loc e heu).mp he,heu,hex⟩,
      fun ⟨e,he,heu,hex⟩ => ⟨e,(loc e heu).mpr he,heu,hex⟩⟩

private theorem matching_closed_congr {M M' : Finset (Edge n)} {s : Finset (Fin n)}
    (loc : ∀ u ∈ s, ∀ e : Edge n, e.Incident u → (e ∈ M ↔ e ∈ M')) :
    (∀ f ∈ M, f.lo ∈ s ↔ f.hi ∈ s) ↔ (∀ f ∈ M', f.lo ∈ s ↔ f.hi ∈ s) := by
  constructor
  · intro h e he
    exact ⟨fun hl => (h e ((loc _ hl e (.inl rfl)).mpr he)).mp hl,
      fun hh => (h e ((loc _ hh e (.inr rfl)).mpr he)).mpr hh⟩
  · intro h e he
    exact ⟨fun hl => (h e ((loc _ hl e (.inl rfl)).mp he)).mp hl,
      fun hh => (h e ((loc _ hh e (.inr rfl)).mp he)).mpr hh⟩

private theorem opt_on_region {B B' : Finset (Edge n)} {s : Finset (Fin n)}
    (w : Edge n → ℕ) (eq : inducedEdges B s = inducedEdges B' s) :
    localBest B w s = localBest B' w s := by
  exact congrArg (fun E => Resources.localOpt E w) eq

/-- One update consumes at most L+1 layers of the current graph and matching. -/
theorem seedRound_agrees (H B B' M M' : Finset (Edge n)) (w : Edge n → ℕ)
    (z : Fin n → Bool) (L : ℕ) (root : Fin n) (r : ℕ)
    (bH : B ⊆ H) (bH' : B' ⊆ H) (hm : Feasible B M) (hm' : Feasible B' M')
    (bEq : agreeAt H root (r+1+L) B B') (mEq : agreeAt H root (r+1+L) M M') :
    agreeAt H root r (seedRound B M w L z) (seedRound B' M' w L z) := by
  classical
  intro u hu e heu
  by_cases inH : e ∈ H
  · have lo : e.lo ∈ ball H root (r+1) :=
      (mem_ball_succ _ _ _ _).mpr (.inr ⟨u,hu,e,inH,heu,.inl rfl⟩)
    let Z := Finset.univ.filter (fun v => z v = true)
    let E := inducedEdges B Z
    let E' := inducedEdges B' Z
    have sub : E ⊆ H := fun f hf => bH (Finset.mem_filter.mp hf).1
    have sel : agreeAt H root (r+1+L) E E' := by
      intro v hv f hf; simp only [E,E',inducedEdges,Finset.mem_filter,bEq _ hv f hf]
    let s := explored E e.lo L
    have same : explored E' e.lo L = s := (explored_congr sub lo L sel).symm
    have near : s ⊆ ball H root (r+1+L) := explored_ambient sub lo L
    have cl := matching_closed_congr (s:=s) (fun v hv => mEq v (near hv))
    have ie : inducedEdges B s = inducedEdges B' s := by
      ext f; simp only [inducedEdges,Finset.mem_filter]
      by_cases h : f.lo ∈ s
      · rw [bEq f.lo (near h) f (.inl rfl)]
      · simp [h]
    have old := mEq.shorten (by omega : r ≤ r+1+L) u hu e heu
    refine (seedRound_edge_local B M w z L e).trans (Iff.trans ?_ (seedRound_edge_local B' M' w z L e).symm)
    change edgeChoice B M w e L Z s ↔ edgeChoice B' M' w e L Z (explored E' e.lo L)
    rw [same]
    unfold edgeChoice ready
    rw [cl,opt_on_region w ie,old]
  · have ha : e ∉ seedRound B M w L z := fun h => inH (bH ((seedRound_feasible_mono w L hm z).1.1 h))
    have hb : e ∉ seedRound B' M' w L z := fun h => inH (bH' ((seedRound_feasible_mono w L hm' z).1.1 h))
    simp [ha,hb]

theorem seedOutput_agrees (H B B' : Finset (Edge n)) (w : Edge n → ℕ)
    (zs : List (Fin n → Bool)) (L : ℕ) (root : Fin n) (r : ℕ)
    (bH : B ⊆ H) (bH' : B' ⊆ H) (M M' : Finset (Edge n))
    (hm : Feasible B M) (hm' : Feasible B' M')
    (bEq : agreeAt H root (r+zs.length*(L+1)) B B') (mEq : agreeAt H root (r+zs.length*(L+1)) M M') :
    agreeAt H root r (seedOutput B w L M zs) (seedOutput B' w L M' zs) := by
  induction zs generalizing M M' with
  | nil => simpa [seedOutput] using mEq
  | cons z zs ih =>
    have ar : r + zs.length*(L+1) + 1 + L = r + (z::zs).length*(L+1) := by simp; ring
    apply ih _ _ (seedRound_feasible_mono w L hm z).1 (seedRound_feasible_mono w L hm' z).1
    · apply bEq.shorten; rw [←ar]; omega
    · exact seedRound_agrees H B B' M M' w z L root _ bH bH' hm hm' (ar ▸ bEq) (ar ▸ mEq)

/-- With the random tape fixed, the output at a root is exactly the output
of running the same algorithm on its induced radius-(T(L+1)+1) graph view. -/
theorem seedOutput_view (B : Finset (Edge n)) (w : Edge n → ℕ) (zs : List (Fin n → Bool))
    (L : ℕ) (v : Fin n) (e : Edge n) (hev : e.Incident v) :
    e ∈ seedOutput B w L ∅ zs ↔
      e ∈ seedOutput (view B v (zs.length*(L+1)+1)) w L ∅ zs := by
  let R := zs.length*(L+1)
  let B' := view B v (R+1)
  have eq : agreeAt B v R B B' := by
    intro u hu f hf; constructor
    · intro he
      have reach {x} (hx : f.Incident x) : x ∈ ball B v (R+1) :=
        (mem_ball_succ _ _ _ _).mpr (.inr ⟨u,hu,f,he,hf,hx⟩)
      exact Finset.mem_filter.mpr ⟨he,reach (.inl rfl),reach (.inr rfl)⟩
    · exact fun h => (Finset.mem_filter.mp h).1
  apply seedOutput_agrees B B B' w zs L v 0 (fun _ h => h) (Finset.filter_subset ..)
    ∅ ∅ ⟨Finset.empty_subset _,isMatching_empty⟩ ⟨Finset.empty_subset _,isMatching_empty⟩
    (by simpa using eq) (fun _ _ _ _ => Iff.rfl) v (Finset.mem_singleton_self _) e hev

end MatchingPTAS.Improvement
