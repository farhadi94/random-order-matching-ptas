import MatchingPTAS.ImprovementSeedRadius
import MatchingPTAS.ImprovementSeedData

/-! # Locality in both the edge weights and all private random bits -/
noncomputable section
namespace MatchingPTAS.Improvement
open LocalPatterns
variable {n : ℕ}

def labelsAgree (H : Finset (Edge n)) (v : Fin n) (r : ℕ) (w w' : Edge n → ℕ) :=
  ∀ u ∈ ball H v r, ∀ e ∈ H, e.Incident u → w e = w' e

def colorsAgree (H : Finset (Edge n)) (v : Fin n) (r : ℕ) (z z' : Fin n → Bool) :=
  ∀ u ∈ ball H v r, z u = z' u

/-- Two runs on the same graph may have completely different external weights,
random bits, and incumbent edges. An update at a queried vertex agrees when
the relevant data agree through radius L+2. -/
theorem seedRound_data (B M M' : Finset (Edge n)) (w w' : Edge n → ℕ)
    (z z' : Fin n → Bool) (L : ℕ) (root : Fin n) (r : ℕ)
    (hm : Feasible B M) (hm' : Feasible B M')
    (mEq : agreeAt B root (r+(L+2)) M M')
    (labels : labelsAgree B root (r+(L+2)) w w')
    (colors : colorsAgree B root (r+(L+2)) z z') :
    agreeAt B root r (seedRound B M w L z) (seedRound B M' w' L z') := by
  classical
  intro u hu e heu
  by_cases inB : e ∈ B
  · have lo : e.lo ∈ ball B root (r+1) :=
      (mem_ball_succ _ _ _ _).mpr (.inr ⟨u,hu,e,inB,heu,.inl rfl⟩)
    let Z := Finset.univ.filter (fun v => z v = true)
    let Z' := Finset.univ.filter (fun v => z' v = true)
    let E := inducedEdges B Z
    let E' := inducedEdges B Z'
    have Zsame {v} (hv : v ∈ ball B root (r+(L+2))) : v ∈ Z ↔ v ∈ Z' := by
      simp only [Z,Z',Finset.mem_filter,colors v hv]
    have sel : agreeAt B root (r+1+L) E E' := by
      intro v hv f hf
      by_cases fb : f ∈ B
      · have endpoint {x} (hfx : f.Incident x) : x ∈ ball B root (r+(L+2)) := by
          have h := (mem_ball_succ B root x (r+1+L)).mpr (.inr ⟨v,hv,f,fb,hf,hfx⟩)
          rwa [show r+1+L+1 = r+(L+2) by omega] at h
        simp only [E,E',inducedEdges,Finset.mem_filter,Zsame (endpoint (.inl rfl)),Zsame (endpoint (.inr rfl))]
      · simp [E,E',inducedEdges,fb]
    let s := explored E e.lo L
    have sub : E ⊆ B := Finset.filter_subset ..
    have same : explored E' e.lo L = s := (explored_congr sub lo L sel).symm
    have near : s ⊆ ball B root (r+(L+2)) :=
      (explored_ambient sub lo L).trans (ball_grows _ _ (by omega))
    have sc : (s ⊆ Z) ↔ (s ⊆ Z') :=
      ⟨fun h v hv => (Zsame (near hv)).mp (h hv),fun h v hv => (Zsame (near hv)).mpr (h hv)⟩
    have matchClosed (A A' : Finset (Edge n)) (agree : ∀v∈s, ∀f : Edge n, f.Incident v → (f∈A ↔ f∈A')) :
        (∀ f ∈ A, f.lo∈s ↔ f.hi∈s) → (∀ f ∈ A', f.lo∈s ↔ f.hi∈s) :=
      fun h f hf => ⟨fun hl => (h f ((agree _ hl f (.inl rfl)).mpr hf)).mp hl,
        fun hh => (h f ((agree _ hh f (.inr rfl)).mpr hf)).mpr hh⟩
    have cl := Iff.intro (matchClosed M M' (fun v hv => mEq v (near hv)))
      (matchClosed M' M (fun v hv f hf => (mEq v (near hv) f hf).symm))
    have op := localBest_congr (B:=B) (B':=B) (s:=s) w w' rfl (fun f hf =>
      labels f.lo (near (Finset.mem_filter.mp hf).2.1) f (Finset.mem_filter.mp hf).1 (.inl rfl))
    have old := mEq.shorten (by omega : r ≤ r+(L+2)) u hu e heu
    refine (seedRound_edge_local B M w z L e).trans (Iff.trans ?_ (seedRound_edge_local B M' w' z' L e).symm)
    change edgeChoice B M w e L Z s ↔ edgeChoice B M' w' e L Z' (explored E' e.lo L)
    rw [same]; unfold edgeChoice ready
    rw [sc,cl,op,old]
  · have ha : e ∉ seedRound B M w L z := fun h => inB ((seedRound_feasible_mono w L hm z).1.1 h)
    have hb : e ∉ seedRound B M' w' L z' := fun h => inB ((seedRound_feasible_mono w' L hm' z').1.1 h)
    simp [ha,hb]

/-- The two tapes can differ arbitrarily outside the stated ball. At most
one fresh bit per local vertex per round is read. -/
theorem seedOutput_data (B : Finset (Edge n)) (w w' : Edge n → ℕ) (zs zs' : List (Fin n → Bool))
    (L : ℕ) (root : Fin n) (r : ℕ) (M M' : Finset (Edge n))
    (hm : Feasible B M) (hm' : Feasible B M')
    (mEq : agreeAt B root (r+zs.length*(L+2)) M M')
    (labels : labelsAgree B root (r+zs.length*(L+2)) w w')
    (tapes : List.Forall₂ (colorsAgree B root (r+zs.length*(L+2))) zs zs') :
    agreeAt B root r (seedOutput B w L M zs) (seedOutput B w' L M' zs') := by
  induction zs generalizing zs' M M' with
  | nil =>
    cases tapes
    exact mEq.shorten (by simp)
  | cons z zs ih =>
    cases tapes with
    | cons colors tail =>
      have ar : r + zs.length*(L+2) + (L+2) = r + (z::zs).length*(L+2) := by simp; ring
      have shr : r+zs.length*(L+2) ≤ r+(z::zs).length*(L+2) := by rw [←ar]; omega
      apply ih _ _ _ (seedRound_feasible_mono w L hm z).1 (seedRound_feasible_mono w' L hm' _).1
      · apply seedRound_data B M M' w w' _ _ L root _ hm hm' (ar ▸ mEq) (ar ▸ labels) (ar ▸ colors)
      · exact fun v hv => labels v (ball_grows _ _ shr hv)
      · exact tail.imp (fun _ _ h v hv => h v (ball_grows _ _ shr hv))

end MatchingPTAS.Improvement
