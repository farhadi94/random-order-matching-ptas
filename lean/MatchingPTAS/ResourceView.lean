import MatchingPTAS.LocalSupport

/-! # Building the local graph view by repeated scans of an already stored edge array -/
namespace MatchingPTAS.Resources
open LocalPatterns
variable {n : ℕ}

def offer (old active : Finset (Fin n)) (e : Edge n) :=
  if e.lo∈old ∨ e.hi∈old then insert e.lo (insert e.hi active) else active

def layer (es : List (Edge n)) (old : Finset (Fin n)) :=
  es.foldl (offer old) old

theorem layer_from (es : List (Edge n)) (old active : Finset (Fin n)) (w : Fin n) :
    w ∈ es.foldl (offer old) active ↔ w ∈ active ∨
      ∃e∈es,(e.lo∈old ∨ e.hi∈old) ∧ e.Incident w := by
  induction es generalizing active with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih]; simp only [List.mem_cons]
    by_cases h : e.lo∈old ∨ e.hi∈old
    · simp only [offer,h,if_true,Finset.mem_insert,Edge.Incident]; grind
    · simp only [offer,h,if_false]; grind

def layers (es : List (Edge n)) (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | r+1 => layer es (layers es v r)

theorem layers_eq (es : List (Edge n)) (v : Fin n) (r : ℕ) : layers es v r = ball es.toFinset v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext u
    rw [layers,layer,ih,layer_from,mem_ball_succ]
    apply or_congr_right
    constructor
    · rintro ⟨e,he,h,heu⟩
      rcases h with h | h
      · exact ⟨e.lo,h,e,List.mem_toFinset.mpr he,.inl rfl,heu⟩
      · exact ⟨e.hi,h,e,List.mem_toFinset.mpr he,.inr rfl,heu⟩
    · rintro ⟨x,hx,e,he,hex,heu⟩
      exact ⟨e,List.mem_toFinset.mp he,by rcases hex with rfl|rfl; exact .inl hx; exact .inr hx,heu⟩

/-- The frozen 'old' layer prevents an edge scan from traversing multiple hops. -/
def readView (es : List (Edge n)) (v : Fin n) (r : ℕ) : List (Edge n) :=
  let near := layers es v r
  es.filter (fun e => decide (e.lo∈near ∧ e.hi∈near))

theorem readView_eq (es : List (Edge n)) (v : Fin n) (r : ℕ) :
    (readView es v r).toFinset = view es.toFinset v r := by
  classical ext e; simp [readView,view,layers_eq]

/-- At any intermediate point in a pass the mutable vertex set fits in the
next ambient ball; edge order and the degree of vertices outside the view
cannot create transient extra records. -/
theorem partial_layer (pre suf : List (Edge n)) (v : Fin n) (r : ℕ) :
    let es := pre++suf
    let old := layers es v r
    pre.foldl (offer old) old ⊆ ball es.toFinset v (r+1) := by
  dsimp only; rw [layers_eq]
  intro u hu
  rw [layer_from] at hu; apply (mem_ball_succ _ _ _ _).mpr
  rcases hu with h | ⟨e,he,h,heu⟩
  · exact .inl h
  · have he' : e ∈ (pre++suf).toFinset := List.mem_toFinset.mpr (List.mem_append_left _ he)
    rcases h with h|h
    · exact .inr ⟨e.lo,h,e,he',.inl rfl,heu⟩
    · exact .inr ⟨e.hi,h,e,he',.inr rfl,heu⟩

theorem view_edge_cap (B : Finset (Edge n)) (v : Fin n) (r D d : ℕ)
    (hdeg : ∀u,(neighbors B u).card≤D) (hinc : ∀u,(incident B u).card≤d) :
    (view B v r).card ≤ (1+D)^r*d := by
  classical
  have sub : view B v r ⊆ (ball B v r).biUnion (incident B) := by
    intro e he
    obtain ⟨heb,hl,_⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨e.lo,hl,Finset.mem_filter.mpr ⟨heb,.inl rfl⟩⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hinc u)).trans
    (Nat.mul_le_mul_right _ (ball_card B v r D hdeg)))

/-- The view takes r expansion scans and one output filter. On bounded-degree
stored graphs the working sets fit a constant number of vertex and edge IDs. -/
theorem readView_workspace (es : List (Edge n)) (nodup : es.Nodup) (v : Fin n) (r D d : ℕ)
    (hdeg : ∀u,(neighbors es.toFinset u).card≤D) (hinc : ∀u,(incident es.toFinset u).card≤d) :
    (layers es v r).card ≤ (1+D)^r ∧ (readView es v r).length ≤ (1+D)^r*d ∧
    ∀ pre suf, es=pre++suf → ∀ t, t<r →
      (pre.foldl (offer (layers es v t)) (layers es v t)).card ≤ (1+D)^r := by
  have hnd : (readView es v r).Nodup := nodup.filter _
  refine ⟨layers_eq es v r ▸ ball_card _ _ r D hdeg,?_,?_⟩
  · rw [← List.toFinset_card_of_nodup hnd,readView_eq]
    exact view_edge_cap _ _ r D d hdeg hinc
  · intro pre suf eq t ht; subst es
    apply (Finset.card_le_card (partial_layer pre suf v t)).trans
    exact ((Finset.card_le_card (ball_grows _ _ (by omega : t+1≤r))).trans (ball_card _ _ _ _ hdeg))

end MatchingPTAS.Resources
