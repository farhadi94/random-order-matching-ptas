import MatchingPTAS.ImprovementTheorem
import MatchingPTAS.ImprovementIsolation
import MatchingPTAS.PriceRoundIteration

/-! A prescribed pattern of vertex colors makes a positive alternating
exchange cross a cut in its entirety. The replacement consists only of
edges of the original comparison matching. -/
namespace MatchingPTAS.OuterCut
open Finset Improvement SimpleGraph
open scoped Sym2
variable {n : ℕ}

private theorem opposite_parity {i j : ℕ} (h : i%2 ≠ j%2) :
    decide (i%2=0) ≠ decide (j%2=0) := by
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;> simp_all

private theorem color_walk {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (f : V → Bool) (h : ∀ i < p.length, f (p.getVert i) ≠ f (p.getVert (i+1))) :
    ∀ x y, s(x,y) ∈ p.edges → f x ≠ f y := by
  intro x y he
  obtain ⟨i,hi,eq⟩ := p.mk_mem_edges_iff_exists.mp he
  rcases Sym2.eq_iff.mp eq with ⟨hx,hy⟩|⟨hy,hx⟩
  · simpa only [← hx,← hy] using h i hi
  · simpa only [← hx,← hy] using (h i hi).symm

private theorem index_color {V : Type*} (p : ℕ → V) (k : ℕ)
    (inj : Set.InjOn p {i | i ≤ k}) :
    ∃ f : V → Bool, ∀ i ≤ k, f (p i) = decide (i%2=0) := by
  classical
  let P (x : V) := ∃ i ≤ k, p i = x
  let f (x : V) := if h : P x then decide (h.choose%2=0) else false
  refine ⟨f,?_⟩
  intro i hi
  have hx : P (p i) := ⟨i,hi,rfl⟩
  have heq := inj hx.choose_spec.1 hi hx.choose_spec.2
  simp [f,hx,heq]

theorem has_pattern {V : Type*} [Fintype V] {G : SimpleGraph V} (h : PathOrEvenCycle G) :
    ∃ f : V → Bool, ∀ x y, G.Adj x y → f x ≠ f y := by
  classical
  rcases h with ⟨a,b,p,hpath,_,_,hedges⟩|⟨a,p,hcyc,heven,_,_,hedges⟩
  · obtain ⟨f,hf⟩ := index_color p.getVert p.length hpath.getVert_injOn
    refine ⟨f,fun x y hxy => color_walk p f (by
      intro i hi; rw [hf i hi.le,hf (i+1) hi]; apply opposite_parity; omega) x y ((hedges x y).mp hxy)⟩
  · obtain ⟨f,hf⟩ := index_color p.getVert (p.length-1) hcyc.getVert_injOn'
    have hf' (i : ℕ) (hi : i ≤ p.length) : f (p.getVert i)=decide (i%2=0) := by
      rcases lt_or_eq_of_le hi with h|rfl
      · exact hf i (by omega)
      · have hzero := hf 0 (Nat.zero_le _)
        simpa [Nat.even_iff.mp heven] using hzero
    refine ⟨f,fun x y hxy => color_walk p f (by
      intro i hi; rw [hf' i hi.le,hf' (i+1) hi]; apply opposite_parity; omega) x y ((hedges x y).mp hxy)⟩

def onSet (s : Finset (Fin n)) (E : Finset (Edge n)) := E.filter (fun e => e.lo ∈ s)

structure Pattern (M P : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n)) where
  add : Finset (Edge n)
  target : Fin n → Bool
  comparison : add ⊆ P
  contained : ∀ e ∈ add, e.lo ∈ s ∧ e.hi ∈ s
  closed : ∀ e ∈ M, e.lo ∈ s ↔ e.hi ∈ s
  improves : value w (onSet s M)+1 ≤ value w add
  cross_old : ∀ e ∈ onSet s M, target e.lo ≠ target e.hi
  cross_add : ∀ e ∈ add, target e.lo ≠ target e.hi

theorem pattern_of_ordered {M P : Finset (Edge n)} {w : Edge n → ℕ} {s : Finset (Fin n)}
    (good : OrderedGain M P w s) : Nonempty (Pattern M P w s) := by
  classical
  obtain ⟨K,hKP,root,hroot,_,⟨_,hpath⟩,_,hgain⟩ := good
  let E := M ∪ K
  let key := vertexClass E
  let H := (graphOf E).induce (s : Set (Fin n))
  obtain ⟨color,hcolor⟩ := has_pattern (G := H) hpath
  let f (v : Fin n) := if h : v ∈ s then color ⟨v,h⟩ else false
  have iffkey (v : Fin n) : v ∈ s ↔ key v=s := by
    rw [← hroot]
    exact ⟨fun h => vertexClass_eq_of_mem h,fun h => h ▸ mem_vertexClass.mpr rfl⟩
  have cl (e) (he : e ∈ E) : e.lo ∈ s ↔ e.hi ∈ s := by
    rw [iffkey,iffkey,show key e.lo=key e.hi from vertexClass_closed E e he]
  have eCross (e) (he : e ∈ E) (hl : e.lo ∈ s) : f e.lo ≠ f e.hi := by
    have hr := (cl e he).mp hl
    have adj : H.Adj (⟨e.lo,hl⟩:s) (⟨e.hi,hr⟩:s) :=
      ⟨e.lt.ne,e,he,Or.inl rfl,Or.inr rfl⟩
    simpa only [f,dif_pos hl,dif_pos hr] using hcolor _ _ adj
  have tagged (A : Finset (Edge n)) : inside key {s} A = onSet s A := by
    ext e; simp [inside,onSet,iffkey]
  have equation := value_flip key {s} M K w
  change value w M + 1 ≤ value w (flip key {s} M K) at hgain
  rw [tagged,tagged] at equation
  refine ⟨onSet s K,f,fun _ he => hKP (mem_filter.mp he).1,?_,
    fun e he => cl e (mem_union_left _ he),by omega,?_,?_⟩
  · intro e he
    obtain ⟨hk,hl⟩ := mem_filter.mp he
    exact ⟨hl,(cl e (mem_union_right _ hk)).mp hl⟩
  · intro e he
    exact eCross e (mem_union_left _ (mem_filter.mp he).1) (mem_filter.mp he).2
  · intro e he
    exact eCross e (mem_union_right _ (mem_filter.mp he).1) (mem_filter.mp he).2

end MatchingPTAS.OuterCut
