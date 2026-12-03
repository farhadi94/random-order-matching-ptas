import MatchingPTAS.ResourceBank

/-! # The archive controller's actual return value on a fixed physical stream -/
namespace MatchingPTAS.Resources
open Improvement
variable {n k cap : ℕ}

theorem retainedWeight_consistent (bank : Bank n k cap) (units : Record n→ℕ) (w : Edge n→ℕ)
    (agree : ∀r∈retained bank,units r=w r.edge) {e : Edge n} (he : e∈retainedGraph bank) :
    retainedWeight bank units e=w e := by
  obtain ⟨r,hr,er⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have exists' : ((retained bank).find? (fun r => decide (r.edge=e))).isSome :=
    List.find?_isSome.mpr ⟨r,hr,by simpa using er⟩
  cases h : (retained bank).find? (fun r => decide (r.edge=e)) with
  | none => simp [h] at exists'
  | some r =>
    have hit : (fun s : Record n => decide (s.edge=e)) r=true := List.find?_some (p := fun s : Record n => decide (s.edge=e)) (a:=r) (l:=retained bank) h
    have edge : r.edge=e := of_decide_eq_true hit
    simp only [retainedWeight,h]
    exact (agree r (List.mem_of_find?_eq_some h)).trans (congrArg w edge)

theorem machine_finish_on_stream (select : Bank n k cap → Fin k → Record n → Bool)
    (units : Record n→ℕ) (L W : ℕ) (xs : List (Record n)) :
    let A := archiveMachine select units L W
    (A.read A.start xs).bind A.finish =
      PMF.pure (finishBank (xs.foldl (bankWrite select) (emptyBank n k cap)) units L W) := by
  dsimp only
  change ((archiveMachine select units L W).read (PMF.pure (emptyBank n k cap)) xs).bind _ = _
  rw [machine_read]
  change (PMF.pure _).bind (fun b : Bank n k cap => PMF.pure (finishBank b units L W)) = _
  rw [PMF.pure_bind]

/-- Capturing the archive optimum, decoding, and dropping a short suffix
account for precisely the 5η budget used by the outer weight-band merge. -/
theorem horizon_decode_loss {η pref archived total out : ℝ} (small : η≤1/2)
    (p : 0≤pref) (tot : 0≤total) (suffix : (1-3*η)*total≤pref)
    (stored : (1-η)*pref≤archived) (decoded : (1-η)*archived≤out) : (1-5*η)*total≤out := by
  have both := archive_decode_loss η archived pref out (by linarith) p stored decoded
  have sub := mul_le_mul_of_nonneg_left suffix (by linarith : 0≤1-2*η)
  nlinarith [mul_nonneg (sq_nonneg η) tot]

/-- Decoder guarantee evaluated in the underlying physical integer weight
table. The lookup used by the machine still consults only retained records. -/
theorem archive_machine_physical (a : ℝ) (ha : 0<a) (W : ℕ) (hW : 0<W) :
    ∃L : ℕ, ∀ (n k cap : ℕ) (select : Bank n k cap → Fin k → Record n → Bool)
      (units : Record n→ℕ) (w : Edge n→ℕ) (xs : List (Record n)),
      (∀r∈xs,1≤units r ∧ units r≤W) → (∀r∈xs,units r=w r.edge) →
      let b := xs.foldl (bankWrite select) (emptyBank n k cap)
      let M := finishBank b units L W
      Feasible (xs.map Record.edge).toFinset M ∧
      ∀P,Feasible (retainedGraph b) P → (1-a)*(value w P:ℝ)≤value w M := by
  obtain ⟨L,alg⟩ := archive_machine_decoder a ha W hW
  refine ⟨L,?_⟩
  intro n k cap select units w xs bound consistent
  let b := xs.foldl (bankWrite select) (emptyBank n k cap)
  obtain ⟨f,orig,performance⟩ := alg n k cap select units xs bound
  have same {e : Edge n} (he : e∈retainedGraph b) : retainedWeight b units e = w e :=
    retainedWeight_consistent b units w (fun r hr => consistent r (retained_source select xs hr)) he
  have weights (Q : Finset (Edge n)) (sub : Q ⊆ retainedGraph b) : value (retainedWeight b units) Q=value w Q :=
    Finset.sum_congr rfl (fun e he => same (sub he))
  refine ⟨⟨orig,f.2⟩,?_⟩
  intro P hp
  have result := performance P hp
  rwa [weights P hp.1,weights _ f.1] at result

/-- Return every actual archived physical record of a selected edge. In a
simple input stream a selected label has its unique original rational weight. -/
def selectedRecords (bank : Bank n k cap) (M : Finset (Edge n)) : Finset (Record n) :=
  (retained bank).toFinset.filter (fun x => x.edge∈M)

theorem selectedRecords_spec (bank : Bank n k cap) (M : Finset (Edge n)) (inside : M ⊆ retainedGraph bank) :
    selectedRecords bank M ⊆ (retained bank).toFinset ∧ (selectedRecords bank M).image Record.edge = M := by
  refine ⟨Finset.filter_subset ..,?_⟩
  ext e;constructor
  · intro h;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h;exact (Finset.mem_filter.mp hx).2
  · intro h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (inside h))
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,eq ▸ h⟩,eq⟩

theorem selectedRecords_provenance (select : Bank n k cap → Fin k → Record n → Bool) (xs : List (Record n))
    (M : Finset (Edge n)) :
    selectedRecords (xs.foldl (bankWrite select) (emptyBank n k cap)) M ⊆ xs.toFinset :=
  fun _ h => List.mem_toFinset.mpr (retained_source select xs (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))

end MatchingPTAS.Resources
