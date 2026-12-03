import MatchingPTAS.CausalCallLayout
import MatchingPTAS.ResourceBankEOF
import MatchingPTAS.PriceRoundBounds

/-! The distribution of the physical boxes at EOF, the original objective,
and the matching actually emitted by the quota-based one-pass program. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PriceRound Resources UnknownLength Improvement
open scoped Classical
variable {n k cap b : ℕ}

def frameLaw (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (allowed : Frame n k cap b → Bool) (quotas : PMF (List (Window k × ℕ))) (G : GraphInput n) :
    PMF (Option (Frame n k cap b)) :=
  let A:=knownCopy c colors allowed quotas
  G.uniformOrder.bind fun xs=>(A.read A.start xs).map Prod.snd

def frameOutput (c : CopyCode n k cap b) (s : Option (Frame n k cap b)) : Finset (Edge n) :=
  s.elim ∅ (unpackFrame c)

theorem frame_output (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (allowed : Frame n k cap b → Bool) (quotas : PMF (List (Window k × ℕ))) (G : GraphInput n) :
    (knownCopy c colors allowed quotas).output G=(frameLaw c colors allowed quotas G).map (frameOutput c) := by
  unfold frameLaw OnePass.output
  rw [PMF.map_bind]
  congr 1
  funext xs
  let A:=knownCopy c colors allowed quotas
  let p : PMF (ClockPC (Window k) × Option (Frame n k cap b)):=A.read A.start xs
  change p.bind (fun q=>PMF.pure (frameOutput c q.2))=(p.map Prod.snd).map (frameOutput c)
  rw [PMF.map_comp]
  rfl

theorem origin_weights (G : GraphInput n) (w : Edge n → ℕ) (agree : ∀e∈G.edges,G.w e=(w e:ℚ))
    (M : Finset (Edge n)) (inside : M⊆G.edges) : (weight G.w M:ℝ)=mass w M := by
  rw [←weight_cast]
  congr 1
  exact sum_congr rfl (fun e he=>agree e (inside he))

theorem physical_opt_le (G : GraphInput n) (w : Edge n → ℕ) (agree : ∀e∈G.edges,G.w e=(w e:ℚ)) :
    (optimumWeight G.edges G.w:ℝ)≤opt G.edges w := by
  obtain ⟨inside,hmatch⟩:=(optimumMatching_spec G.edges G.w).1
  unfold optimumWeight
  rw [origin_weights G w agree _ inside]
  exact mass_le_opt _ _ _ ⟨inside,hmatch⟩

theorem original_records (B : Vector (Box (Record n) cap) k) (G : GraphInput n)
    (source : ∀x∈retained (bankOf B),x∈G.records) : retainedGraph (bankOf B)⊆G.edges := by
  intro e he
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp he)
  exact ((G.mem_records _).mp (source r hr)).1

/-- One sparse-archive witness yields a quality guarantee for the actual
returned original-edge matching, with a single additional decoding loss. -/
theorem decode_physical (ε : ℝ) (he : 0<ε) (small : ε≤1/2) (W : ℕ) (hW : 0<W) :
    ∃L : ℕ,∀{n k cap b : ℕ} (c : CopyCode n k cap b) (s : Frame n k cap b) (G : GraphInput n)
      (w : Edge n → ℕ),c.radius=L → c.weightBound=W →
      (∀e∈G.edges,G.w e=(w e:ℚ)) → (∀e∈G.edges,1≤w e ∧ w e≤W) →
      (∀x∈G.records,c.units x=w x.edge) →
      (∀x∈retained (bankOf s.boxes),x∈G.records) →
      (∃M,Feasible (retainedGraph (bankOf s.boxes)) M ∧ (1-ε)*opt G.edges w≤mass w M) →
      G.good (2*ε) (frameOutput c (some s)) := by
  obtain ⟨L,decodeOk⟩:=bounded_decoder ε he W hW
  refine ⟨L,?_⟩
  intro n k cap b c s G w hr hw orig bounds units source quality
  let B:=bankOf s.boxes
  have sub:=original_records s.boxes G source
  have same {e} (inside : e∈retainedGraph B) : retainedWeight B c.units e=w e :=
    retainedWeight_consistent B c.units w (fun x hx=>units x (source x hx)) inside
  have values (P : Finset (Edge n)) (inside : P⊆retainedGraph B) :
      ((value (retainedWeight B c.units) P:ℕ):ℝ)=mass w P := by
    have eq : value (retainedWeight B c.units) P=value w P :=
      sum_congr rfl (fun e he=>same (inside he))
    rw [eq];simp [value,mass]
  have bounded (e) (he : e∈retainedGraph B) : 1≤retainedWeight B c.units e ∧ retainedWeight B c.units e≤W := by
    rw [same he];exact bounds _ (sub he)
  obtain ⟨feas,dec⟩:=decodeOk n (retainedGraph B) (retainedWeight B c.units) bounded
  obtain ⟨M,inBox,approx⟩:=quality
  have d:=dec M inBox
  rw [values M inBox.1,values _ feas.1] at d
  change G.good (2*ε) (unpackFrame c s)
  rw [unpackFrame_eq]
  change G.good (2*ε) (finishBank B c.units c.radius c.weightBound)
  rw [hr,hw]
  refine ⟨⟨feas.1.trans sub,feas.2⟩,?_⟩
  unfold finishBank
  rw [origin_weights G w orig _ (feas.1.trans sub)]
  have nonneg : 0≤opt G.edges w := by unfold opt mass;positivity
  exact (mul_le_mul_of_nonneg_left (physical_opt_le G w orig) (by linarith : 0≤1-2*ε)).trans
    (archive_decode_loss ε _ _ _ (by linarith) nonneg approx d)

end MatchingPTAS.CausalCall
