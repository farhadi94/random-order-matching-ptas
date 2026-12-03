import MatchingPTAS.ResourcePriceWork
import MatchingPTAS.ImprovementSeedRadiusData

/-! Equality of the executable endpoint callback on its full input and
its induced, degree-bounded rooted view. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset Improvement LocalPatterns OuterCut PriceRound
variable {n k b cap : ℕ}

private theorem next_vertex {H : Finset (Edge n)} {v u w : Fin n} {e : Edge n} {j : ℕ}
    (atU : u∈ball H v j) (edge : e∈H) (eu : e.Incident u) (ew : e.Incident w) : w∈ball H v (j+1) :=
  (mem_ball_succ ..).mpr (.inr ⟨u,atU,e,edge,eu,ew⟩)

private theorem complete_view (H : Finset (Edge n)) (v : Fin n) (j : ℕ) :
    agreeAt H v j H (view H v (j+1)) := by
  intro u hu e eu
  exact ⟨fun he=>mem_filter.mpr ⟨he,next_vertex hu he eu (.inl rfl),next_vertex hu he eu (.inr rfl)⟩,
    fun h=>(mem_filter.mp h).1⟩

private theorem trim_agree {H A B : Finset (Edge n)} {v : Fin n} {j : ℕ} (Ain : A⊆H)
    (h : agreeAt H v (j+1) A B) (d : ℕ) : agreeAt H v j (trim A d) (trim B d) := by
  intro u hu e eu
  have edge := h.shorten (Nat.le_succ j) u hu e eu
  by_cases he : e∈A
  · have same (w : Fin n) (ew : e.Incident w) : incident A w=incident B w := by
      have near := next_vertex hu (Ain he) eu ew
      ext f
      simp only [incident,mem_filter]
      exact and_congr_left (fun inc=>h w near f inc)
    simp only [trim,mem_filter,edge,same e.lo (.inl rfl),same e.hi (.inr rfl)]
  · simp [trim,he,edge.not.mp he]

private theorem free_agree {H A B : Finset (Edge n)} {v : Fin n} {j : ℕ} (p : agreeAt H v j A B)
    (side : Fin n→Bool) {w : Fin n} (near : w∈ball H v j) : w∈free A side ↔ w∈free B side := by
  simp only [free,mem_filter,mem_univ,true_and]
  exact ⟨fun h e he inc=>h e ((p w near e inc).mpr he) inc,fun h e he inc=>h e ((p w near e inc).mp he) inc⟩

private theorem price_depth {H A B : Finset (Edge n)} {v w : Fin n} (Ain : A⊆H) (weights : Edge n→ℝ)
    (t j : ℕ) (h : agreeAt H v (j+t) A B) (near : w∈ball H v j) :
    Price.agreeToDepth A B weights weights t w := by
  induction t generalizing j w with
  | zero=>trivial
  | succ t ih=>
    have localEdge:=h.shorten (by omega : j≤j+(t+1)) w near
    have inc (e : Edge n) : (e.lo=w ∨ e.hi=w)→e.Incident w := fun p=>p.elim (fun h=>.inl h.symm) (fun h=>.inr h.symm)
    refine ⟨?_,fun _ _=>rfl,ih j (h.shorten (by omega)) near,?_⟩
    · ext e
      simp only [Price.incidentEdges,mem_filter]
      exact and_congr_left fun he=>localEdge e (inc e he)
    · intro e he
      have pos : e.Incident (Price.otherEndpoint w e) := by unfold Price.otherEndpoint;split <;> simp [Edge.Incident]
      have nxt := next_vertex near (Ain (mem_filter.mp he).1) (inc e (mem_filter.mp he).2) pos
      exact ih (j+1) (h.shorten (by omega)) nxt

private theorem physical_old_labels (r : TestRecipe k b) (cs : Vector (Finset (Fin n)) k)
    (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n)) (A B : Finset (Edge n)) (e : Edge n)
    (agree : e∈A ↔ e∈B) : e∈physicalOld r cs boxes rows A ↔ e∈physicalOld r cs boxes rows B := by
  simp only [physicalOld,clear,mem_filter,mem_image]
  apply and_congr_left'
  constructor <;> rintro ⟨x,mem,rfl⟩ <;> refine ⟨x,?_,rfl⟩
  · obtain ⟨hx,tag⟩:=mem_filter.mp mem
    obtain ⟨row,keep⟩:=List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr ⟨row,decide_eq_true (agree.mp (of_decide_eq_true keep))⟩),tag⟩
  · obtain ⟨hx,tag⟩:=mem_filter.mp mem
    obtain ⟨row,keep⟩:=List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr ⟨row,decide_eq_true (agree.mpr (of_decide_eq_true keep))⟩),tag⟩

def callbackRadius (r : TestRecipe k b) := r.iterations+1+r.seedBits.length*(r.seedLimit+1)+2

theorem priceAnswer_view (r : TestRecipe k b) (units : Record n→ℕ) (colors : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n))
    (T : Finset (Edge n)) (v : Fin n) (positive : 0<r.common) :
    priceAnswer r units colors cs boxes rows v (view (trim T r.newCutoff) v (callbackRadius r))=
      priceAnswer r units colors cs boxes rows v T := by
  classical
  let H:=trim T r.newCutoff
  let t:=r.iterations
  let z:=r.seedBits.map (markSide colors)
  let k₀:=z.length*(r.seedLimit+1)
  let j:=t+1+k₀
  let V:=view H v (j+1+1)
  let old:=physicalOld r cs boxes rows
  let w:=retainedWeight (fun i : Fin k=>boxes[i.val]) units
  let side:=markSide colors r.cut
  let M (A : Finset (Edge n)):=seedOutput (trim (old A) r.oldCutoff) w r.seedLimit ∅ z
  let B (A : Finset (Edge n)):=select A (free (M A) side) side
  have viewEq : view H v (callbackRadius r)=V := by simp [V,j,k₀,z,t,callbackRadius,Nat.add_assoc]
  have Vinc : V⊆H := filter_subset ..
  have closed : trim V r.newCutoff=V := by
    apply Finset.Subset.antisymm (filter_subset ..)
    apply (subset_trim_iff Subset.rfl _).mpr
    intro w _
    exact (card_le_card (show incident V w⊆incident H w from filter_subset_filter _ Vinc)).trans (trim_degree ..)
  have initial : agreeAt H v (j+1) H V := complete_view H v (j+1)
  have tags : agreeAt H v (j+1) (old H) (old V) := fun u hu e inc=>physical_old_labels r cs boxes rows H V e (initial u hu e inc)
  have subH : old H⊆H := physicalOld_subset ..
  have subV : old V⊆V := physicalOld_subset ..
  have seeds : agreeAt H v (t+1) (M H) (M V) := seedOutput_agrees H _ _ w z r.seedLimit v (t+1)
    ((filter_subset ..).trans subH) ((filter_subset ..).trans (subV.trans Vinc)) ∅ ∅
    ⟨empty_subset _,isMatching_empty⟩ ⟨empty_subset _,isMatching_empty⟩ (trim_agree subH tags _) (fun _ _ _ _=>Iff.rfl)
  have bEdge : agreeAt H v t (B H) (B V) := by
    intro u hu e eu
    have labels:=initial.shorten (by dsimp [j];omega : t≤j+1) u hu e eu
    by_cases he : e∈H
    · have endpoint (x : Fin n) (ex : e.Incident x) := free_agree seeds side (next_vertex hu he eu ex)
      simp only [B,select,mem_filter,labels,endpoint e.lo (.inl rfl),endpoint e.hi (.inr rfl)]
    · simp [B,select,he,labels.not.mp he]
  have prices := Price.priceIterates_local (B H) (B V) (fun e=>(w e:ℝ)) (fun e=>(w e:ℝ))
    r.priceLimit ((r.step:ℝ)/r.common) ((r.reg:ℝ)/r.common) ((r.penalty:ℝ)/r.common) t v
    (price_depth (show B H⊆H from filter_subset ..) _ t 0 (by simpa only [Nat.zero_add] using bEdge) (mem_singleton_self _))
  have root : v∈ball H v (t+1) := ball_grows H v (Nat.zero_le _) (mem_singleton_self _)
  have allowed := free_agree seeds side root
  rw [viewEq]
  apply Bool.eq_iff_iff.mpr
  have nearSpec:=priceAnswer_spec r units colors cs boxes rows v V positive
  have fullSpec:=priceAnswer_spec r units colors cs boxes rows v T positive
  dsimp only at nearSpec fullSpec
  rw [closed] at nearSpec
  apply nearSpec.trans
  apply Iff.trans _ fullSpec.symm
  exact (and_congr allowed (by rw [prices])).symm

/-- Before the fresh degree cutoff one additional layer records the degrees
of both endpoints of every relevant edge. -/
theorem view_after_raw_view (T : Finset (Edge n)) (d : ℕ) (v : Fin n) (r : ℕ) :
    view (trim (view T v (r+2)) d) v r=view (trim T d) v r := by
  let A:=trim T d
  let B:=trim (view T v (r+2)) d
  have sub : A⊆T := filter_subset ..
  have near : agreeAt T v r A B :=
    trim_agree Subset.rfl (complete_view T v (r+1)) d
  have root : v∈ball T v 0 := mem_singleton_self _
  have same := explored_congr sub root r (by simpa only [Nat.zero_add] using near)
  simp only [explored_eq_ball] at same
  ext f
  change (f∈view B v r) ↔ (f∈view A v r)
  simp only [view,mem_filter,←same]
  apply and_congr_left
  intro ⟨lo,_⟩
  exact (near _ (ball_sub sub v r lo) _ (.inl rfl)).symm

def acquisitionRadius (r : TestRecipe k b) := callbackRadius r+2

theorem priceAnswer_raw_view (r : TestRecipe k b) (units : Record n→ℕ) (colors : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n))
    (T : Finset (Edge n)) (v : Fin n) (positive : 0<r.common) :
    priceAnswer r units colors cs boxes rows v (view T v (acquisitionRadius r))=priceAnswer r units colors cs boxes rows v T := by
  let f:=priceAnswer r units colors cs boxes rows v
  have eq:=congrArg f (view_after_raw_view T r.newCutoff v (callbackRadius r))
  exact (priceAnswer_view r units colors cs boxes rows _ v positive).symm.trans
    (eq.trans (priceAnswer_view r units colors cs boxes rows T v positive))

theorem priceAnswer_core_view (r : TestRecipe k b) (units : Record n→ℕ) (colors : Vector (Finset (Fin n)) b)
    (cs : Vector (Finset (Fin n)) k) (boxes : Vector (Box (Record n) cap) k) (rows : List (Record n))
    (T : Finset (Edge n)) (v : Fin n) (positive : 0<r.common) :
    priceAnswer r units colors cs boxes rows v (view (trim T r.newCutoff) v (acquisitionRadius r))=priceAnswer r units colors cs boxes rows v T := by
  let H:=trim T r.newCutoff
  have closed : trim H r.newCutoff=H := Subset.antisymm (filter_subset ..)
    ((subset_trim_iff Subset.rfl _).mpr (fun v _=>trim_degree T r.newCutoff v))
  have raw:=priceAnswer_raw_view r units colors cs boxes rows H v positive
  have old:=priceAnswer_view r units colors cs boxes rows H v positive
  rw [closed] at old
  exact raw.trans (old.symm.trans (priceAnswer_view r units colors cs boxes rows T v positive))

end MatchingPTAS.Resources
