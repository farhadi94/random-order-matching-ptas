import MatchingPTAS.CausalInnerSeries

/-! Physical endpoint samples, the outer marker moment, the prefix event
and the attained unweighted slot ranks imply the weighted inner guarantee.
There is no oracle for cutoff stability, old/new graph agreement, price
detection or a weighted matching gain. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength PriceRound OuterCut Price LocalPatterns EligibilityStability
open scoped Classical

theorem inner_terminal (W : ℕ) (hW : 0<W) (τ β : ℝ) (ht : 0<τ) (ht' : τ≤1/32) (hb : 0<β) :
    let N:=roundCount W τ β
    let m:=4*τ/W
    let kPrice:=1/τ
    ∃T : ℕ→ ℕ, ∀C : ℝ,0≤C→ ∃ξ : ℝ,0<ξ ∧ ∀{n k cap : ℕ}
      (s : InnerSeries n k cap W) (P : Finset (Edge n)) (E : Finset (Edge n)) (r : ℝ)
      (slot : ℕ→ Test W τ→ Fin k),
      0≤r →  r≤opt s.G s.w →
      (∀i<N, s.early i⊆E) →  mass s.w (P∩E)≤τ*opt s.G s.w →
      ((∑v,((ball (clear s.X s.H) v (s.R+2)).card-1)^2 : ℕ):ℝ) ≤ C*r →
      (∀i<N,((s.Z i).card:ℝ)≤ξ*r) →
      (∀i<N,∀p,(slot i p).val<s.offset (i+1)) →
      (∀i<N,∀p,
        let a:=s.data hW i
        let z:=priceIterates a.view a.wr W (1/(m+kPrice*s.degree i)) m kPrice (T (s.degree i))
        let F:=vertexTest a τ p z
        let J:=(s.J i).filter (fun e=>publicTest a τ p e)
        β*(optimumWeight (keepVertices J F) (fun _=>1):ℝ) ≤
          (optimumWeight (keepVertices (edgeSet (s.eligibleSlot hW τ i p (slot i p))) F) (fun _=>1):ℝ)+
            (β*a.mu τ/4)*r) →
      Inner s.G s.H (s.K N) s.seed P s.w s.side (32*τ*opt s.G s.w) := by
  dsimp only
  obtain ⟨T,useRounds⟩:=inner_from_rounds W hW τ β ht ht' hb
  refine ⟨T,?_⟩
  intro C hC
  obtain ⟨ξ,hξ,mag⟩:=tolerance_before_sampling (tolerance W τ β) C (round_constants_pos W hW τ β ht hb).2 hC
  refine ⟨ξ,hξ,?_⟩
  intro n k cap s P E r slot hr hr' past loss mom censored previous hits
  let N:=roundCount W τ β
  let a:=s.data hW
  have degree (i) (v : Fin n) : (incidentEdges (a i).view v).card≤s.degree i := by
    apply fresh_view_degree (a i) (s.degree i) (clear (coveredVertices (s.sample i)) (s.K i))
    exact (fresh_trim_eq (s.K i) (s.sample i) (s.degree i)).symm
  apply useRounds s.G s.H (s.K N) s.seed P E s.w s.side a s.degree
    (fun _=>⟨rfl,rfl,rfl⟩) (fun i _=>⟨s.freeMask hW i,rfl⟩) Subset.rfl (fun _ _=>rfl)
    (fun i _=>degree i) (fun i _=>s.H_sub i)
  · intro i hi e he notEarly
    by_cases inK : e∈s.K i
    · exact mem_union_left _ inK
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,inK⟩,fun h=>notEarly (past i hi h)⟩)
  · exact loss
  · intro i hi
    exact (realized_tolerance s.G s.H (s.K i) (s.J i) (s.K (i+1)) s.X (s.Z i) s.R s.d
      (seedRule s.w s.zs s.L s.side) s.side s.w W hW s.weights (s.H_sub i) (s.K_grow i) (s.K_valid _)
      (s.J_valid i) (s.apart i) ξ C r (tolerance W τ β) hξ.le hC hr hr' mag (censored i hi) mom).2.2
  · intro i hi
    apply capture_from_slots (a i) τ β r ht hb.le hr' _ (fun p=>s.eligibleSlot hW τ i p (slot i p))
    · intro p
      exact (image_mono Record.edge (filter_subset _ _)).trans (slot_kept s.boxes _ _ (previous i hi p))
    · intro p e he
      obtain ⟨x,hx,rfl⟩:=mem_image.mp he
      exact (mem_filter.mp hx).2
    · exact hits i hi

end MatchingPTAS.CausalCall
