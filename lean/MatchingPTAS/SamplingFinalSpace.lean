import MatchingPTAS.SamplingSuffixPredicate

/-! # Storage tail for the departure-index suffix sampling rule -/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset LocalPatterns
variable {n : ℕ}

/-- The terminal graph has a fixed small cover and small total degree above
the last scale. The graph may otherwise be dense or have high-degree hubs. -/
theorem terminal_size (G T : Finset (Edge n)) (hT : T ⊆ G)
    (Z : Finset (Fin n)) (cover : ∀ e ∈ T, e.lo ∈ Z ∨ e.hi ∈ Z)
    (D H : ℝ) (hD : 0 ≤ D) (heavy : ∑ v, (if D < (incident G v).card then ((incident G v).card : ℝ) else 0) ≤ H) :
    (T.card : ℝ) ≤ Z.card * D + H := by
  classical
  have sub : T ⊆ Z.biUnion (incident G) := by
    intro e he; rcases cover e he with h | h
    · exact mem_biUnion.mpr ⟨e.lo,h,mem_filter.mpr ⟨hT he,Or.inl rfl⟩⟩
    · exact mem_biUnion.mpr ⟨e.hi,h,mem_filter.mpr ⟨hT he,Or.inr rfl⟩⟩
  have H1 : (T.card:ℝ) ≤ ∑ v ∈ Z, ((incident G v).card:ℝ) := by exact_mod_cast ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
  let hi (v : Fin n) : ℝ := if D < (incident G v).card then ((incident G v).card:ℝ) else 0
  have non (v : Fin n) : 0 ≤ hi v := by dsimp [hi]; split <;> positivity
  have one (v : Fin n) : ((incident G v).card:ℝ) ≤ D+hi v := by dsimp [hi]; split_ifs <;> linarith
  have H2 := Finset.sum_le_sum (s := Z) (fun v _ => one v)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at H2
  have H3 := (Finset.sum_le_univ_sum_of_nonneg (s := Z) non).trans heavy
  linarith

end MatchingPTAS.LoadTransfer
namespace MatchingPTAS.Sampling
open Finset LoadTransfer LocalPatterns Real
variable {n : ℕ}

def departureMass (N : ℕ) (exit : Fin n → ℕ) (a : ℕ → ℚ) (e : Edge n) : ℚ :=
  ∑ i ∈ range (min N (min (exit e.lo) (exit e.hi)+1)), a i

def departureHash (N : ℕ) (exit : Fin n → ℕ) (a : ℕ → ℚ) (S : Finset (Edge n)) (e : Edge n) : ℚ :=
  if e ∈ S then (if e ∈ internalEdges S (activeVertices exit N) then 1 else min 1 (departureMass N exit a e)) else 0

/-- Exponential overflow bound for the actual public rule, with no hypotheses
about individual realized hash bits. All deterministic budgets are stage-start
quantities charged to the rank-sized sets in the paper. -/
theorem public_suffix_space (N : ℕ) (R : ℕ → Finset (Edge n)) (exit : Fin n → ℕ) (valid : ∀ v, exit v ≤ N)
    (a : ℕ → ℚ) (ha : ∀ i, 0 ≤ a i) (S : Finset (Edge n)) (unseen : ∀ i ≤ N, S ⊆ R i)
    (C Z E : Finset (Fin n)) (cover : ∀ e ∈ S, e.lo ∈ Z ∨ e.hi ∈ Z)
    (D : ℕ → ℝ) (hD : ∀ i ≤ N, 0 < D i) (A B V : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (rates : ∀ j ≤ N, ∑ i ∈ (range N).filter (fun i => i ≤ j), (a i:ℝ) ≤ A/D j)
    (tail : ℕ → ℝ) (overscale : ∀ i ≤ N, ∑ v, (if D i < (LocalPatterns.incident (stageGraph R exit i) v).card then ((LocalPatterns.incident (stageGraph R exit i) v).card : ℝ) else 0) ≤ tail i)
    (cap : ∀ v ∉ E, LoadTransfer.load N (stageGraph R exit) (fun i => (a i:ℝ)) (eligible C) v ≤ B)
    (err : ∑ v ∈ E, LoadTransfer.load N (stageGraph R exit) (fun i => (a i:ℝ)) (eligible C) v ≤ V)
    (L : ℕ) :
    ((mean (departureHash N exit a S) (fun z => if L ≤ acceptedCount z then 1 else 0):ℚ):ℝ) ≤
      exp (((Z ∩ C).card+Cᶜ.card)*B+2*V+(Cᶜ.card*A+∑ i ∈ range (N+1), (A/D i)*tail i)+Z.card*D N+tail N - L*log 2) := by
  classical
  let G := stageGraph R exit
  let w := fun i => (a i:ℝ)
  let x := edgeMass N G w
  let T := internalEdges S (activeVertices exit N)
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; exact_mod_cast ha i
  have nn (e : Edge n) : 0 ≤ x e := Finset.sum_nonneg fun i _ => by split <;> simp [hw]
  have dm (e : Edge n) : 0 ≤ departureMass N exit a e := Finset.sum_nonneg fun i _ => ha i
  have hp (e : Edge n) : 0 ≤ departureHash N exit a S e ∧ departureHash N exit a S e ≤ 1 := by
    unfold departureHash; split_ifs <;> simp [dm]
  have hx (e : Edge n) (he : e ∈ S) : x e = ((departureMass N exit a e:ℚ):ℝ) := by
    dsimp only [x,G]; rw [suffix_rate_lookup N R exit w S (fun i hi => unseen i hi.le) e he]; unfold departureMass; push_cast; rfl
  have O := outside_from_public_exits N R exit w hw S unseen Cᶜ valid D hD A hA rates tail overscale
  have MB := suffix_mass_budget N G w hw S C Z E cover x nn (suffix_load_le N G w hw S C) B V _ hB cap err O
  have tsub : T ⊆ G N := by
    intro e he; obtain ⟨hs,hv⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨unseen N le_rfl hs,hv⟩
  have TB := terminal_size (G N) T tsub Z (fun e he => cover e (mem_filter.mp he).1) (D N) (tail N) (hD N le_rfl).le (overscale N le_rfl)
  apply (suffix_archive_space S T (departureHash N exit a S) hp (fun e he => by simp [departureHash,he]) x nn _ _ MB L).trans
  · apply Real.exp_le_exp.mpr; linarith
  · intro e he ht; simp only [departureHash, if_pos he, if_neg (show e ∉ internalEdges S (activeVertices exit N) from ht)]
    rw [hx _ he]; exact_mod_cast min_le_right (1:ℚ) (departureMass N exit a e)

end MatchingPTAS.Sampling
