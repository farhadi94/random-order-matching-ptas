import MatchingPTAS.ResourceScoreGrid

/-! # A single public coefficient denominator for the analytic score and
all numerical guards. The off-graph test need not be fixed in advance. -/
namespace MatchingPTAS.Resources
open LocalPatterns SamplingDriver

def ExactKernel (P : Polynomial ℚ) (K C : ℕ) : Prop :=
  ∀ {n} (cfg : Config n) (i : ℕ) (v : Fin n) (records : List (Record n))
      (answer : Finset (Edge n)→Bool) (table : Vector ℚ (cfg.support+1))
      (_tab : ∀j : Fin (cfg.support+1),table[j.val]=P.eval (j.val:ℚ)) {a d : ℕ}
      (_pa : 0<a) (_pd : 0<d) (_ad : a≤d) (_rate : cfg.referenceRate i=(a:ℚ)/d)
      (_score : ∀S,cfg.score v S=rawScore P (fun T=>if answer T then 1 else 0) K S^2),
      let program : ScoreKernel := ⟨cfg.radius,cfg.support,K,C,a,d,cfg.candidateRate i,cfg.size i,table⟩
      program.integerScore v records answer=cfg.size i*refEstimate cfg i (records.map Record.edge).toFinset v

def BoundedKernel (P : Polynomial ℚ) (K C A : ℕ) : Prop :=
  ∀{n} (g : ScoreKernel) (t : ℕ) (rows : List (Record n)) (v : Fin n)
      (answer : Finset (Edge n)→Bool),g.inner=K → g.common=C →
      (∀j : Fin (g.support+1),g.polynomialValues[j.val]=P.eval (j.val:ℚ)) → 0<t →
      (physicalNumerator g t rows v answer).natAbs ≤
        (g.support+1)*(rows.length+1)^g.support*(A*t^g.support)

theorem kernel_certificate (P : Polynomial ℚ) (K : ℕ) :
    ∃C A : ℕ,0<C ∧ ExactKernel P K C ∧ BoundedKernel P K C A := by
  obtain ⟨C,A,pC,exact⟩:=driver_counter P K
  refine ⟨C,A,pC,?_,?_⟩
  ·
    intro n cfg i v records answer table tab a d pa pd ad rate score
    let es := (records.map Record.edge).dedup
    have nodup : es.Nodup := List.nodup_dedup _
    have value := exact cfg i v es nodup (fun T=>if answer T then 1 else 0)
        (fun T=>by cases answer T <;> simp) score table tab pa pd ad rate
    apply congrArg (cfg.size i * ·)
    have hs : es.toFinset=(records.map Record.edge).toFinset := by ext e;simp [es]
    simpa only [hs] using value.1
  · intro n g t rows v answer kEq cEq table pt
    let f:=fun T=>if answer T then (1:ℚ) else 0
    let cfg : Config n:=
      ⟨g.radius,g.support,fun _ T=>rawScore P f K T^2,fun _=>1/(t:ℚ),fun _=>1,fun _=>1,fun _=>0⟩
    let es:=(rows.map Record.edge).dedup
    let L:=readView es v g.radius
    have h:=exact cfg 0 v es (List.nodup_dedup _) f (fun T=>by dsimp [f];split <;> simp)
      (fun _=>rfl) g.polynomialValues table (a:=1) (d:=t) (by decide) pt pt (by simp [cfg])
    have bound:=h.2
    have eqn : physicalNumerator g t rows v answer=stageCounter L.get
        (tableCoeff (fun j=>if h:j<g.support+1 then g.polynomialValues[j] else 0) f K) g.support C 1 t := by
      unfold physicalNumerator
      rw [kEq,cEq]
    rw [eqn]
    rw [←Int.natCast_natAbs] at bound
    have len : L.length≤rows.length := (List.length_filter_le _ _).trans (by
      simpa using (List.dedup_sublist (rows.map Record.edge)).length_le)
    apply LE.le.trans _ (Nat.mul_le_mul_right (A*t^g.support) (Nat.mul_le_mul_left (g.support+1)
      (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) g.support)))
    exact_mod_cast (show (stageCounter L.get (tableCoeff (fun j=>if h:j<g.support+1 then g.polynomialValues[j] else 0) f K) g.support C 1 t).natAbs ≤
        ((g.support+1)*(L.length+1)^g.support*(A*t^g.support):ℕ) from by
      apply Int.ofNat_le.mp
      push_cast
      convert bound using 1 <;> push_cast <;> dsimp [cfg] <;> ring)

end MatchingPTAS.Resources
