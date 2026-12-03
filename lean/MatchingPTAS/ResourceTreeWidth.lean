import MatchingPTAS.ResourceEntireTree
import MatchingPTAS.ResourceBitCost

/-! # A deterministic bit cap and the failure probability for the entire program -/
namespace MatchingPTAS.Resources
namespace CoinPlan
variable {A B : Type} {U V w : ℕ}

theorem width_map (x : CoinPlan A U) (f : A→B) (h : x.widthBound w) : (x.mapPlan f).widthBound w := by
  induction x with
  | done a=>trivial
  | request a d ha hd nx ih=>exact ⟨h.1,fun b=>ih b (h.2 b)⟩

theorem width_bump (x : CoinPlan A U) (h : x.widthBound w) : x.bump.widthBound w := by
  induction x with
  | done a=>trivial
  | request a d ha hd nx ih=>exact ⟨h.1,fun b=>ih b (h.2 b)⟩

theorem width_pad (x : CoinPlan A U) (k : ℕ) (h : x.widthBound w) : (x.pad k).widthBound w := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact width_bump _ ih

theorem width_lift (x : CoinPlan A U) (fit : U≤V) (h : x.widthBound w) : (x.liftTo fit).widthBound w := by
  have transport {i j : ℕ} (e : i=j) (z : CoinPlan A i) : (e ▸ z).widthBound w=z.widthBound w := by cases e;rfl
  simp only [liftTo,transport];exact width_pad _ _ h

@[simp] theorem width_bump_iff (x : CoinPlan A U) : x.bump.widthBound w ↔ x.widthBound w := by
  induction x with
  | done a=>rfl
  | request a d ha hd nx ih=>simp only [bump,widthBound,ih]

@[simp] theorem width_pad_iff (x : CoinPlan A U) (k : ℕ) : (x.pad k).widthBound w ↔ x.widthBound w := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [pad,width_bump_iff,ih]

@[simp] theorem width_lift_iff (x : CoinPlan A U) (fit : U≤V) : (x.liftTo fit).widthBound w ↔ x.widthBound w := by
  have transport {i j : ℕ} (e : i=j) (z : CoinPlan A i) : (e ▸ z).widthBound w=z.widthBound w := by cases e;rfl
  simp only [liftTo,transport,width_pad_iff]
theorem width_then (x : CoinPlan A U) (f : A→CoinPlan B V) (h : x.widthBound w)
    (k : ∀a,(f a).widthBound w) : (x.thenPlan f).widthBound w := by
  induction x with
  | done a=>exact width_pad _ _ (k a)
  | request a d ha hd nx ih=>exact ⟨h.1,fun b=>ih b (h.2 b)⟩

end CoinPlan
variable {n k cap b c w : ℕ}
def CoinFits (p : ℚ) (w : ℕ) := (clippedChance p).den≤2^w

theorem fits_zero (w : ℕ) : CoinFits 0 w := by
  simp only [CoinFits,clippedChance,max_self,min_eq_right (by norm_num : (0:ℚ)≤1),Rat.den_zero];exact Nat.one_le_pow _ _ (by decide)

theorem node_width {A : Type} {U} (p : ℚ) (nx : Bool→CoinPlan A U) (h : CoinFits p w)
    (next : ∀b,(nx b).widthBound w) : (ratNode p nx).widthBound w := ⟨h,next⟩

theorem step_width {A X : Type} (p : X→A→ℚ) (f : X→A→Bool→A) (xs : List X) (s : A)
    (h : ∀x a,CoinFits (p x a) w) : (stepTree p f xs s).widthBound w := by
  induction xs generalizing s with
  | nil=>trivial
  | cons x xs ih=>exact node_width _ _ (h x s) (fun z=>ih _)

structure Bounds (code : CopyCode n k cap b) (w : ℕ) : Prop where
  original : ∀j,CoinFits (code.originalRate j) w
  reference : ∀j i,CoinFits (code.referenceRate j i) w
  suffix : ∀j (s : Departure n) (e : Edge n),CoinFits (suffixChance (code.prefixRates j) s e) w

theorem frame_action_width (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (rate : Bounds code w)
    (op : Op (Window k) (Record n)) (s : Option (Frame n k cap b)) : (frameAction code guard op s).widthBound w := by
  cases s with
  | none=>trivial
  | some f=>
    cases op with
    | boundary t=>
      unfold frameAction
      rw [CoinPlan.width_lift_iff];apply CoinPlan.width_map
      cases t with
      | mark g=>
        unfold entryTree
        rw [CoinPlan.width_lift_iff];apply CoinPlan.width_map
        exact step_width _ _ _ _ (fun _ _=>rate.original _)
      | reference g i=>
        unfold entryTree
        rw [CoinPlan.width_lift_iff];apply CoinPlan.width_map
        exact step_width _ _ _ _ (fun _ _=>rate.reference _ _)
      | candidates|degrees|close|freeze=>trivial
    | arrival g x=>
      unfold frameAction
      rw [CoinPlan.width_lift_iff];apply CoinPlan.width_map;unfold voteTree;rw [CoinPlan.width_lift_iff]
      apply step_width
      intro j bits
      unfold voteProbability
      split
      · exact fits_zero _
      · split
        · exact rate.suffix _ _ _
        · exact fits_zero _

theorem ops_width (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (rate : Bounds code w)
    (ops : List (Op (Window k) (Record n))) (s : Option (Frame n k cap b)) : (opsTree code guard ops s).widthBound w := by
  induction ops generalizing s with
  | nil=>trivial
  | cons x xs ih=>exact CoinPlan.width_lift _ _ (CoinPlan.width_then _ _ (frame_action_width _ _ rate x s) ih)

theorem tally_width (p : ℚ) (N r j : ℕ) (h : j+r≤N) (bit : CoinFits p w) : (drawTally p N r j h).widthBound w := by
  induction r generalizing j with
  | zero=>trivial
  | succ r ih=>
    apply node_width _ _ bit
    intro z;cases z <;> exact ih _ _

def requestsFit {J : Type} (ss : List (J×Request)) (w : ℕ) := ∀j p,(j,.random p)∈ss→CoinFits p w

theorem plan_width {J} (N : ℕ) (ss : List (J×Request)) (k : ℕ) (h : k≤N) (bounds : requestsFit ss w) :
    (planTree N ss k h).widthBound w := by
  induction ss generalizing k with
  | nil=>trivial
  | cons t ss ih=>
    have tail : requestsFit ss w := fun j p ok=>bounds j p (List.mem_cons_of_mem _ ok)
    obtain ⟨j,_|p⟩:=t
    · unfold planTree;rw [CoinPlan.width_lift_iff];apply CoinPlan.width_then _ _ (ih _ _ tail);intro;trivial
    · unfold planTree;rw [CoinPlan.width_lift_iff]
      apply CoinPlan.width_then _ _ (tally_width _ _ _ _ _ (bounds j p List.mem_cons_self))
      intro q;apply CoinPlan.width_then _ _ (ih _ _ tail);intro;trivial

/-- All event probabilities are charged once for timeout. The count includes
quota tallies, all currently frozen votes, and replay from previous sparse
archives, independently of the realized densities or prefix outcome. -/
theorem full_bit_budget (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (xs : List (Record n))
    (rates : Bounds code w) (quota : requestsFit ss w) (pubBits : colors.widthBound w)
    (event : Finset (Edge n)→Bool) (m h : ℕ) (count : treeBudget xs.length ss.length k cap c≤2^m) :
    let tree:=physicalTree code guard colors ss xs
    let M:=knownCopy code colors.law guard (drawPlan xs.length ss)
    tree.worstBits (m+h) ≤ treeBudget xs.length ss.length k cap c*((m+h)*w) ∧
    ((((M.read M.start xs).bind M.finish).map event) true).toReal-(1/2:ℝ)^h≤
        tree.cappedMean (m+h) (fun a=>if event a then 1 else 0) := by
  intro tree M
  have wid : tree.widthBound w := by
    apply CoinPlan.width_then _ _ (plan_width _ _ _ _ quota);intro plan
    apply CoinPlan.width_then _ _ pubBits;intro z
    split
    · rw [CoinPlan.width_lift_iff];apply CoinPlan.width_map;exact ops_width _ _ rates _ _
    · trivial
  refine ⟨CoinPlan.worstBits_le _ _ _ wid,?_⟩
  have eq : tree.law=(M.read M.start xs).bind M.finish := physicalTree_law ..
  rw [←eq,←tree_event_law]
  apply CoinPlan.confidence_bits _ m h count
  intro a;split <;> norm_num

end MatchingPTAS.Resources
