import MatchingPTAS.ImprovementSeedRound
import MatchingPTAS.ResourceLocalOpt
import Mathlib.Algebra.BigOperators.Fin

/-! # A deterministic polynomial-time bounded-weight decoder for the stored archive

Enumerate bounded vertex supports with a single base-(n+1) counter. On the
first closed support admitting a strict local optimum improvement, install it.
The short-exchange theorem proves completeness of this search. -/
namespace MatchingPTAS.Resources
open Improvement
variable {n : ℕ}

/-- Digit n denotes an unused slot; all other digits are vertex IDs. -/
def region (n L : ℕ) (c : Fin ((n+1)^L)) : Finset (Fin n) :=
  Finset.univ.biUnion (fun i : Fin L =>
    let j := (finFunctionFinEquiv.symm c : Fin L→Fin (n+1)) i
    if h : j.val<n then {⟨j.val,h⟩} else ∅)

theorem region_le (L : ℕ) (c : Fin ((n+1)^L)) : (region n L c).card ≤ L := by
  unfold region
  apply (Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑ _ : Fin L, 1 := by apply Finset.sum_le_sum; intro i _; dsimp only; split <;> simp
    _ = _ := by simp

theorem region_covers (s : Finset (Fin n)) (L : ℕ) (size : s.card≤L) :
    ∃c,region n L c=s := by
  let enum := s.orderEmbOfFin (k:=s.card) rfl
  let word (i : Fin L) : Fin (n+1) := if h : i.val<s.card then (enum ⟨i.val,h⟩).castSucc else Fin.last n
  refine ⟨finFunctionFinEquiv word,?_⟩
  ext v
  simp only [region,Equiv.symm_apply_apply,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i.val<s.card
    · have hm := s.orderEmbOfFin_mem rfl ⟨i.val,h⟩
      have hv : v=enum ⟨i.val,h⟩ := by simpa [word,h] using hi
      exact hv ▸ hm
    · simp [word,h] at hi
  · intro hv
    have full := s.image_orderEmbOfFin_univ (k:=s.card) rfl
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (full.symm ▸ hv)
    refine ⟨i.castLE size,?_⟩
    simpa [word,i.isLt] using eq.symm

def offersGain (B M : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n)) : Prop :=
  (∀e∈M,e.lo∈s ↔ e.hi∈s) ∧ value w (inducedEdges M s) < value w (localOpt (inducedEdges B s) w)

instance (B M : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n)) :
    Decidable (offersGain B M w s) := inferInstanceAs (Decidable
      ((∀e∈M,e.lo∈s ↔ e.hi∈s) ∧ value w (inducedEdges M s) < value w (localOpt (inducedEdges B s) w)))

def install (B M : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n)) : Finset (Edge n) :=
  M.filter (fun e => e.lo∉s) ∪ localOpt (inducedEdges B s) w

theorem install_gain (B M : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n))
    (hm : Feasible B M) (ok : offersGain B M w s) :
    Feasible B (install B M w s) ∧ value w M+1 ≤ value w (install B M w s) := by
  have sep : Separated {s} id := by intro x hx y hy neq; simp only [Finset.mem_singleton] at hx hy; exact (neq (hx.trans hy.symm)).elim
  have r := replaceCells_spec B M w {s} {s} hm sep (by intro x hx; simpa using Finset.mem_singleton.mp hx ▸ ok.1)
     (fun _ h => h) (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact ok.2)
  simpa [replaceCells,install,localBest] using r

def firstPassing {N : ℕ} (p : Fin N → Bool) (k : ℕ) (h : k≤N) : Option (Fin N) :=
  match k with
  | 0 => none
  | k+1 => if p ⟨k,h⟩ then some ⟨k,h⟩ else firstPassing p k (by omega)

theorem firstPassing_spec {N : ℕ} (p : Fin N → Bool) (k) (h : k≤N) :
    (∀ j,firstPassing p k h=some j → p j=true) ∧
    (firstPassing p k h=none → ∀ j : Fin N,j.val<k → p j=false) := by
  induction k with
  | zero => simp [firstPassing]
  | succ k ih =>
    let i : Fin N := ⟨k,h⟩
    by_cases hi : p i = true
    · simp [firstPassing,show p ⟨k,h⟩=true from hi]
    · have hf : p i = false := Bool.eq_false_iff.mpr hi
      simp only [firstPassing,show p ⟨k,h⟩=false from hf,Bool.false_eq_true,if_false]
      refine ⟨(ih (by omega)).1,?_⟩
      intro none j hj
      by_cases small : j.val<k
      · exact (ih (by omega)).2 none j small
      · have eq : j=i := Fin.ext (by dsimp [i]; omega)
        exact eq ▸ hf

def findRegion (B M : Finset (Edge n)) (w : Edge n → ℕ) (L : ℕ) : Option (Finset (Fin n)) :=
  (firstPassing (fun c => decide (offersGain B M w (region n L c))) ((n+1)^L) le_rfl).map (region n L)

theorem findRegion_spec (B M : Finset (Edge n)) (w : Edge n → ℕ) (L : ℕ) :
    (∀s,findRegion B M w L = some s → offersGain B M w s ∧ s.card≤L) ∧
    (findRegion B M w L = none → ∀s,s.card≤L → ¬offersGain B M w s) := by
  let check (c : Fin ((n+1)^L)) := decide (offersGain B M w (region n L c))
  have spec := firstPassing_spec check ((n+1)^L) le_rfl
  cases eq : firstPassing check ((n+1)^L) le_rfl with
  | none =>
    have hn : findRegion B M w L = none := by change Option.map _ (firstPassing check _ _) = _; rw [eq]; rfl
    refine ⟨by simp [hn],?_⟩
    intro _ s size; obtain ⟨c,rfl⟩ := region_covers s L size
    exact of_decide_eq_false ((spec.2 eq) c c.isLt)
  | some c =>
    have hc : findRegion B M w L=some (region n L c) := by
      change Option.map _ (firstPassing check _ _) = _; rw [eq]; rfl
    refine ⟨?_,by simp [hc]⟩
    intro s hs; rw [hc] at hs; cases hs
    exact ⟨of_decide_eq_true (spec.1 c eq),region_le _ _⟩

def decode (B : Finset (Edge n)) (w : Edge n → ℕ) (L : ℕ) (fuel : ℕ)
    (M : Finset (Edge n)) : Finset (Edge n) :=
  match fuel with
  | 0 => M
  | fuel+1 => match findRegion B M w L with
    | none => M
    | some s => decode B w L fuel (install B M w s)

theorem decode_complete (B P : Finset (Edge n)) (w : Edge n → ℕ) (L : ℕ) (loss : ℝ)
    (detect : ∀M,Feasible B M → (value w M:ℝ)+loss < value w P → ∃s,s.card≤L ∧ offersGain B M w s)
    (fuel : ℕ) (M : Finset (Edge n)) (hm : Feasible B M)
    (budget : value w P ≤ value w M+fuel) (nonneg : 0≤loss) :
    Feasible B (decode B w L fuel M) ∧ (value w P:ℝ) ≤ value w (decode B w L fuel M)+loss := by
  induction fuel generalizing M with
  | zero =>
    have bound : (value w P:ℝ) ≤ value w M := by simp only [Nat.add_zero] at budget; exact_mod_cast budget
    exact ⟨hm,by dsimp [decode]; linarith⟩
  | succ k ih =>
    simp only [decode]
    cases h : findRegion B M w L with
    | none =>
      refine ⟨hm,?_⟩
      by_contra! gap
      obtain ⟨s,size,gain⟩ := detect M hm gap
      exact (findRegion_spec B M w L).2 h s size gain
    | some s =>
      obtain ⟨fe,inc⟩ := install_gain B M w s hm ((findRegion_spec B M w L).1 s h).1
      exact ih _ fe (by omega)

theorem matching_card_vertices {M : Finset (Edge n)} (hm : IsMatching M) : M.card ≤ n := by
  have inj : Set.InjOn Edge.lo (↑M : Set (Edge n)) := by
    intro e he f hf eq
    exact hm e.lo e he f hf (.inl rfl) (.inl eq)
  simpa using (Finset.card_le_card_of_injOn Edge.lo (fun _ _ => Finset.mem_univ _) inj :
    M.card ≤ (Finset.univ : Finset (Fin n)).card)

/-- The returned object is an actual matching on the archive. Search tests at
most (n+1)^L supports per iteration and performs at most Wn strict flips.
The multiplicative loss is exactly the single decoder parameter a. -/
theorem bounded_decoder (a : ℝ) (ha : 0<a) (W : ℕ) (hW : 0<W) :
    ∃L : ℕ, ∀ n (B : Finset (Edge n)) (w : Edge n → ℕ),
      (∀e∈B,1≤w e ∧ w e≤W) →
      let out := decode B w L (W*n) ∅
      Feasible B out ∧ ∀P,Feasible B P → (1-a)*(value w P : ℝ) ≤ value w out := by
  obtain ⟨L,c,hc,packing⟩ := short_improvement_lemma a ha W hW
  refine ⟨L,?_⟩
  intro n B w weights
  have initial : Feasible B ∅ := ⟨Finset.empty_subset _,isMatching_empty⟩
  have solve (P : Finset (Edge n)) (hp : Feasible B P) := by
    let Ω := value w P
    have detect (M) (hm : Feasible B M) (gap : (value w M:ℝ)+a*Ω < value w P) :
        ∃s,s.card≤L ∧ offersGain B M w s := by
      have positive : 0<Ω := by
        by_contra! zer
        have eq : Ω=0 := Nat.eq_zero_of_le_zero zer
        have val : value w P=0 := eq
        rw [eq,val] at gap; simp at gap
        exact (not_lt_of_ge (Nat.cast_nonneg _)) gap
      obtain ⟨sets,qty,info,_⟩ := packing n M P w Ω hm.2 hp.2
        (fun e he => weights e ((Finset.union_subset hm.1 hp.1) he)) le_rfl gap.le
      have poss : 0 < (sets.card:ℝ) := (mul_pos hc (Nat.cast_pos.mpr positive)).trans_le qty
      obtain ⟨s,hs⟩ := Finset.card_pos.mp (Nat.cast_pos.mp poss)
      obtain ⟨size,g,_⟩ := info s hs
      exact ⟨s,size,g.1,localBest_strict w s hm.1 hp.1 g⟩
    have cap : value w P ≤ W*n := calc
      _ ≤ ∑ _e∈P,W := Finset.sum_le_sum (fun e he => (weights e (hp.1 he)).2)
      _ = W*P.card := by simp [mul_comm]
      _ ≤ W*n := Nat.mul_le_mul_left _ (matching_card_vertices hp.2)
    exact decode_complete B P w L (a*Ω) detect (W*n) ∅ initial (by simpa [value] using cap) (by positivity)
  have fe := (solve ∅ initial).1
  refine ⟨fe,?_⟩
  intro P hp
  have g := (solve P hp).2
  linarith

/-- A (1−a) stored archive followed by decoding loses at most 2a overall. -/
theorem archive_decode_loss (a archive optimum returned : ℝ) (hi : a≤1)
    (positive : 0≤optimum) (stored : (1-a)*optimum≤archive)
    (decoded : (1-a)*archive≤returned) : (1-2*a)*optimum ≤ returned := by
  have b := mul_le_mul_of_nonneg_left stored (sub_nonneg.mpr hi)
  nlinarith [mul_nonneg (sq_nonneg a) positive]

end MatchingPTAS.Resources
