import MatchingPTAS.CausalJournalFreeze
import MatchingPTAS.CausalColumnIndependence

/-! Each attained marked training path is an attainable chronology for
the same request program. Appending the terminal computation preserves
the entire freeze-time journal, including on stopped paths. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset EndpointSample SamplingDriver
open scoped Classical NNReal
variable {n k cap b m D : ℕ}

theorem marks_supported (p : ℝ≥0) (pos : 0<p) (small : p<1) (z : Fin m→Bool) :
    z∈(independentFields (fun _ : Fin m=>sampleCoin p small.le)).support:=by
  by_contra outside
  have zero:=((independentFields (fun _ : Fin m=>sampleCoin p small.le)).apply_eq_zero_iff z).mpr outside
  have mass:=fields_mass (fun _ : Fin m=>sampleCoin p small.le) z
  rw [zero,ENNReal.toReal_zero] at mass
  have each (i : Fin m) : 0<((sampleCoin p small.le) (z i)).toReal:=by
    cases z i <;> simp only [sampleCoin,PMF.ofFintype_apply,Bool.cond_false,Bool.cond_true,ENNReal.coe_toReal]
    · exact_mod_cast tsub_pos_of_lt small
    · exact_mod_cast pos
  exact (Finset.prod_pos (s:=univ) (fun x _=>each x)).ne' mass.symm

theorem dated_reachable (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (s mid : Position n k cap b)
    (valid : consumed G s) (q : ℚ) (ok : 0≤q ∧ q≤1) (p : ℝ≥0) (hp : p≤1) (posP : 0<p)
    (small : p<1) (cast : (q:ℝ)=(p:ℝ)) (rate : c.originalRate g=q) (t : ℕ→ℕ) (N : ℕ)
    (X : (Fin m→Bool)→TrainingTest n m) (same : ∀a,(X a).digits=t) (pos : ∀a i,0<(X a).digits i)
    (large : ∀i,i<N→2≤t i) (rates : ∀i,i<N→c.referenceRate g i=1/(t i:ℚ))
    (z : Fin m→Bool) (d : (X z).Tape N 0) (go : mid∈(datedBody (X z) c guard D id tab g s N z d).support) :
    mid∈(physicalRequests c guard D id tab (trainRequests g q t N) s).support := by
  rw [trainRequests,marked_training G c guard D id tab g s valid q ok p hp cast rate t N X same pos large rates]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨z,marks_supported p posP small z,
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨d,tape_supported (X z) (pos z) N 0 d,go⟩⟩

theorem journal_eof (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (later : List (Window k×Request))
    (s : Position n k cap b) (z : Master n k cap b m D)
    (done : z∈((physicalRequests c guard D id tab later s).bind (finishMaster c guard D id tab)).support) :
    z.1=tab ∧ ∃es,z.2.reverseEvents.reverse=s.1.reverseEvents.reverse++es:=by
  obtain ⟨t,orig,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp done
  obtain ⟨part⟩:=requests_interval G c guard id tab later s t orig
  obtain ⟨xs,_,last⟩:=(PMF.mem_support_bind_iff _ _ _).mp tail
  obtain ⟨u,hu,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp last
  obtain ⟨post⟩:=execution_slice c guard id tab (xs.map (Op.arrival none)) t.1 u
    (by simpa only [staticTail,staticRun,PMF.pure_bind] using hu)
  exact ⟨rfl,part.events++post.rows,by rw [post.journal,part.journal,List.append_assoc]⟩

end MatchingPTAS.CausalCall
