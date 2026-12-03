import MatchingPTAS.WeightFullVerification
import MatchingPTAS.WeightOnlineCost

/-! Pass from per-order accounting to one run on a uniformly random
permutation of the original input words. The execution receives only
the words. The retrospective precision bound appears in its guarantee. -/
noncomputable section
namespace MatchingPTAS
open Resources Resources.Serial UnknownLength WeightBlocks
open CausalCall (streamLog)

abbrev WordRun (n : ℕ) := List (InputFraction n) → PMF (MeteredChild (Finset (Edge n)))

structure OnlineReceipt {n : ℕ} (p : StreamingProgram n) (run : WordRun n) (k : ℕ) : Prop where
  value : ∀(xs : List (InputFraction n)) (B : ℕ),(∀a∈xs,a.width≤B) →
    (run xs).map MeteredChild.value=(p.execute B xs).map MeteredChild.value
  usage : ∀(xs : List (InputFraction n)) (B : ℕ),(∀a∈xs,a.width≤B) → ∀z∈(run xs).support,∃y∈(p.execute B xs).support,
    z.value=y.value ∧ z.peak≤k*(y.peak+B+1) ∧ z.work≤y.work+k*(xs.length+1+(B+1)^2)*(y.peak+B+1)

structure OnlineGuarantee {n : ℕ} (p : StreamingProgram n) (run : WordRun n) (ε δ Cs Ct : ℝ)
    (ds dt : ℕ) : Prop where
  matching : ∀G : GraphInput n,∀M∈(p.machine.output G).support,Feasible G.edges M
  approximation : ∀G : GraphInput n,1-δ≤(p.machine.successProbability G ε).toReal
  input : ∀(G : GraphInput n) (encode : Record n → InputFraction n) (B : ℕ),
    (∀x∈G.records,(encode x).width≤B) → (∀x∈G.records,(encode x).record=x) →
    let out:=uniformInputRun G encode run
    let Λ:=streamLog n δ
    out.map MeteredChild.value=p.machine.output G ∧
      (∀z∈out.support,Feasible G.edges z.value ∧ (z.peak:ℝ)≤Cs*n*Λ^ds*(B+Λ) ∧
        (z.work:ℝ)≤Ct*((n:ℝ)+B+Λ)^dt) ∧
      1-δ≤(out.toOuterMeasure {z | G.good ε z.value}).toReal

theorem online_guarantee_of_receipt {ε Cs Ct : ℝ} {ds dt : ℕ} (k : ℕ) (hs : 0<Cs) (ht : 0<Ct) :
    ∃Cs' Ct' : ℝ,0<Cs' ∧ 0<Ct' ∧
      ∀(n : ℕ) (δ : ℝ) (p : StreamingProgram n) (run : WordRun n),0<n → 0<δ → δ≤1 →
      ManuscriptGuarantee p ε δ Cs Ct ds dt → OnlineReceipt p run k →
      OnlineGuarantee p run ε δ Cs' Ct' ds (max dt (ds+4)) := by
  obtain ⟨Cs',Ct',cs,ct,bound⟩:=online_cost_envelope Cs Ct ds dt k hs ht
  refine ⟨Cs',Ct',cs,ct,?_⟩
  intro n δ p run hn hd h1 original receipt
  refine ⟨original.matching,original.approximation,?_⟩
  intro G encode B width correct out Λ
  have measured:=original.resources G encode B width correct
  have size (xs) (ord:xs∈G.uniformOrder.support) : (xs.map encode).length≤n*n:=by
    rw [List.length_map]
    exact ((G.uniformOrder_support xs).mp ord).length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  have widths (xs) (ord:xs∈G.uniformOrder.support) (a) (ha:a∈xs.map encode) : a.width≤B:=by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    exact width x (Finset.mem_toList.mp (((G.uniformOrder_support xs).mp ord).mem_iff.mp hx))
  have law : out.map MeteredChild.value=p.machine.output G:=by
    apply Eq.trans _ measured.1
    dsimp only [out,uniformInputRun];rw [PMF.map_bind,PMF.map_bind]
    apply WeightSparseBank.on_support_public
    intro xs ord
    exact receipt.value _ B (widths xs ord)
  have lower : 1≤Λ:=(CausalCall.confidence_scale n hn δ hd h1).1
  refine ⟨law,?_,?_⟩
  · intro z hz
    obtain ⟨xs,ord,reached⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,value,peak,work⟩:=receipt.usage _ B (widths xs ord) z reached
    have live : y∈(uniformInputRun G encode (p.execute B)).support:=
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨xs,ord,hy⟩
    obtain ⟨space,time⟩:=measured.2 y live
    have feasible : z.value∈(p.machine.output G).support:=by
      rw [←law];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    exact ⟨original.matching G _ feasible,
      bound n B (xs.map encode).length y.peak y.work z.peak z.work Λ hn lower (size xs ord) space time peak work⟩
  · have success:=original.approximation G
    rw [OnePass.successProbability,←law,PMF.toOuterMeasure_map_apply] at success
    exact success

theorem OnlineGuarantee.cardinality {n ds dt : ℕ} {p : StreamingProgram n} {run : WordRun n}
    {ε δ Cs Ct : ℝ} (result : OnlineGuarantee p run ε δ Cs Ct ds dt)
    (G : GraphInput n) (encode : Record n → InputFraction n) (B : ℕ)
    (width : ∀x∈G.records,(encode x).width≤B) (correct : ∀x∈G.records,(encode x).record=x)
    (unit : ∀e∈G.edges,G.w e=1) (P : Finset (Edge n)) (feasible : Feasible G.edges P)
    (best : ∀Q,Feasible G.edges Q→Q.card≤P.card) :
    let out:=uniformInputRun G encode run
    1-δ≤(out.toOuterMeasure {z | Feasible G.edges z.value ∧ (1-ε)*(P.card:ℝ)≤(z.value.card:ℝ)}).toReal := by
  intro out
  have card:=(accuracy_specializes p.machine ε δ (fun G=>⟨result.matching G,result.approximation G⟩)).2.1 G unit P feasible best
  have law:=(result.input G encode B width correct).1
  rw [←law,PMF.toOuterMeasure_map_apply] at card
  exact card

theorem OnlineGuarantee.bipartite {n ds dt : ℕ} {p : StreamingProgram n} {run : WordRun n}
    {ε δ Cs Ct : ℝ} (result : OnlineGuarantee p run ε δ Cs Ct ds dt)
    (G : {G : GraphInput n // ∃χ : Fin n→Bool,∀e∈G.edges,χ e.lo≠χ e.hi})
    (encode : Record n → InputFraction n) (B : ℕ)
    (width : ∀x∈G.val.records,(encode x).width≤B) (correct : ∀x∈G.val.records,(encode x).record=x) :
    1-δ≤((uniformInputRun G.val encode run).toOuterMeasure {z | G.val.good ε z.value}).toReal :=
  (result.input G.val encode B width correct).2.2

end MatchingPTAS
