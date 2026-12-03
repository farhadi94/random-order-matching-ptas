import MatchingPTAS.WeightStreamingProgram
import MatchingPTAS.WeightManuscriptProgram
import MatchingPTAS.WeightRouterPreparedSource
import MatchingPTAS.WeightRouterPeakSources
import MatchingPTAS.WeightPublicComplexity
import MatchingPTAS.Approximation

/-! The public parameters select a single one-pass streaming program.
Its output is a matching on every run, and its worst-case costs include
initialization, all transitions, and the final decoder. -/
noncomputable section
namespace MatchingPTAS
open Resources Resources.Serial UnknownLength WeightBlocks CausalCall

structure ManuscriptGuarantee {n : ℕ} (p : StreamingProgram n) (ε δ Cs Ct : ℝ) (ds dt : ℕ) : Prop where
  matching : ∀G : GraphInput n,∀M∈(p.machine.output G).support,Feasible G.edges M
  approximation : ∀G : GraphInput n,1-δ≤(p.machine.successProbability G ε).toReal
  resources : ∀(G : GraphInput n) (encode : Record n → InputFraction n) (B : ℕ),
    (∀x∈G.records,(encode x).width≤B) → (∀x∈G.records,(encode x).record=x) →
    let out:=uniformInputRun G encode (p.execute B)
    let Λ:=streamLog n δ
    out.map MeteredChild.value=p.machine.output G ∧
      ∀z∈out.support,(z.peak:ℝ)≤Cs*n*Λ^ds*(B+Λ) ∧ (z.work:ℝ)≤Ct*((n:ℝ)+B+Λ)^dt

set_option maxHeartbeats 1200000 in
theorem streaming_matching_ptas (ε : ℝ) (positive : 0<ε) (small : ε<1) :
    ∃(Cs Ct : ℝ)(ds dt : ℕ),0<Cs ∧ 0<Ct ∧ ∀n : ℕ,0<n → ∀δ : ℝ,0<δ → δ≤1 →
      ∃p : StreamingProgram n, ManuscriptGuarantee p ε δ Cs Ct ds dt := by
  let b:=paperBase ε
  have hi : 20≤b:=(paper_base ε positive small).1
  have base : 1<b:=by omega
  have parameters:=manuscript_program ε positive small
  unfold manuscriptProgramStatement at parameters
  obtain ⟨τ,t,s,e,Q,R,H,Z,d,L,store,fee,config⟩:=parameters
  obtain ⟨Z',d',L',readP,ready⟩:=public_fair_jobs t hi t.rounds s e
  obtain ⟨gather,scanBound⟩:=public_gather_cost t hi t.rounds Z d
  let z:=max Z Z'
  let degree:=max d d'
  let limit:=max L L'
  let readTime : Polynomial ℕ:=Polynomial.X*Polynomial.C (readP.eval 1)*Polynomial.X^readP.natDegree
  obtain ⟨space,time,run⟩:=executed_program base limit z degree store fee readP readTime gather
  obtain ⟨Cs,ds,Cspos,spaceBound⟩:=public_peak_bound space
  obtain ⟨Ct,dt,Ctpos,timeBound⟩:=public_time_bound time
  refine ⟨Cs,Ct,ds,dt,Cspos,Ctpos,?_⟩
  intro n hn δ hd one
  let h:=confidenceBits δ
  let v:=logBudget n h
  let cut:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
  let tries:=triesAt t b R H n h
  let A:=routedFairChild t hi t.rounds n h Q cut s e tries
  let D:=fairEOFDecoder t hi t.rounds n h Q cut s e tries
  let r:=fairResidentPlan t hi t.rounds n h Q cut s e tries
  let sc:=fairResidentScan t hi t.rounds n h Q cut s e tries
  obtain ⟨c,paid,table,_,_,acc⟩:=config n hn δ hd one
  obtain ⟨job⟩:=ready n h Q tries hn
  have pos : 0<v:=Nat.succ_pos _
  have widen (a q : ℕ) (az:a≤z) (qd:q≤degree) : a*n*v^q≤z*n*v^degree:=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ az) (Nat.pow_le_pow_right pos qd)
  have ids : n≤2^v:=(Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [v,logBudget];omega))
  let alg : StreamingProgram n :=
    ⟨b,base,A,D,r,sc,job.src,job.reader,job.workspace,v,ids,n*store.eval v,c,
      ⟨_,_,paid⟩,routed_fair_matching t hi t.rounds n h Q cut s e tries⟩
  have timeData (B : ℕ) : job.reader.work ≤ readTime.eval (n+B+v+1):=by
    let x:=n+B+v+1
    have ve : v≤x:=by dsimp [x];omega
    have ne : n≤x:=by dsimp [x];omega
    have upper:=job.work.trans (Nat.mul_le_mul_left n (polynomial_power readP v pos))
    apply upper.trans
    have enlarged:=Nat.mul_le_mul ne (Nat.mul_le_mul_left (readP.eval 1) (Nat.pow_le_pow_left ve readP.natDegree))
    simpa only [readTime,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow,Nat.mul_assoc] using enlarged
  have execute:=run n h hn A D r sc job.src c job.reader ids (routed_fair_matching t hi t.rounds n h Q cut s e tries) paid
    (table.trans (widen _ _ (le_max_left ..) (le_max_left ..)))
    (job.rows.trans (widen _ _ (le_max_right ..) (le_max_right ..)))
    (job.radius.trans (le_max_right ..)) timeData job.space (scanBound n h Q cut s e tries hn table)
  refine ⟨alg,⟨fun G=>(acc G).1,fun G=>(acc G).2,?_⟩⟩
  intro G encode B width correct out Λ
  obtain ⟨law,resources⟩:=execute G encode B width correct
  refine ⟨law,?_⟩
  intro z hz
  obtain ⟨work,mem⟩:=resources z hz
  exact ⟨(Nat.cast_le (α:=ℝ).mpr mem).trans (spaceBound n B hn δ hd one),
    (Nat.cast_le (α:=ℝ).mpr work).trans (timeBound n B hn δ hd one)⟩

/-- All guarantees refer to the metered run on the original input words,
including the probability of the weight event for its returned matching. -/
theorem ManuscriptGuarantee.on_input {n ds dt : ℕ} {p : StreamingProgram n}
    {ε δ Cs Ct : ℝ} (result : ManuscriptGuarantee p ε δ Cs Ct ds dt)
    (G : GraphInput n) (encode : Record n → InputFraction n) (B : ℕ)
    (width : ∀x∈G.records,(encode x).width≤B) (correct : ∀x∈G.records,(encode x).record=x) :
    let out:=uniformInputRun G encode (p.execute B)
    let Λ:=streamLog n δ
    (∀z∈out.support,Feasible G.edges z.value ∧ (z.peak:ℝ)≤Cs*n*Λ^ds*(B+Λ) ∧
      (z.work:ℝ)≤Ct*((n:ℝ)+B+Λ)^dt) ∧
      1-δ≤(out.toOuterMeasure {z | G.good ε z.value}).toReal := by
  intro out Λ
  obtain ⟨law,bounds⟩:=result.resources G encode B width correct
  change out.map MeteredChild.value=p.machine.output G at law
  constructor
  · intro z hz
    have seen : z.value∈(p.machine.output G).support:=by
      rw [←law]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    exact ⟨result.matching G z.value seen,bounds z hz⟩
  · have success:=result.approximation G
    rw [OnePass.successProbability,←law,PMF.toOuterMeasure_map_apply] at success
    exact success

/-- Supply only original edge words to the output routine. The maximum
word width, used by the resource proof, is reconstructed here from the
finite input solely to instantiate that proof. -/
theorem ManuscriptGuarantee.output_without_precision {n ds dt : ℕ} {p : StreamingProgram n}
    {ε δ Cs Ct : ℝ} (result : ManuscriptGuarantee p ε δ Cs Ct ds dt)
    (G : GraphInput n) (encode : Record n → InputFraction n)
    (correct : ∀x∈G.records,(encode x).record=x) :
    (uniformInputRun G encode (p.execute 0)).map MeteredChild.value=p.machine.output G := by
  let B:=G.records.sup (fun x=>(encode x).width)
  have fits (x) (hx:x∈G.records) : (encode x).width≤B:=Finset.le_sup (f:=fun y=>(encode y).width) hx
  have law:=(result.resources G encode B fits correct).1
  apply Eq.trans _ law
  dsimp only [uniformInputRun]
  rw [PMF.map_bind,PMF.map_bind]
  apply congrArg (PMF.bind G.uniformOrder)
  funext xs
  exact (p.price_erasure B (xs.map encode)).symm

theorem ManuscriptGuarantee.specializations {n ds dt : ℕ} {p : StreamingProgram n} {ε δ Cs Ct : ℝ}
    (result : ManuscriptGuarantee p ε δ Cs Ct ds dt) :
    (∀G : GraphInput n,(∀e∈G.edges,G.w e=1) → ∀P : Finset (Edge n),
      Feasible G.edges P → (∀Q,Feasible G.edges Q→Q.card≤P.card) →
      1-δ≤((p.machine.output G).toOuterMeasure {M | Feasible G.edges M ∧ (1-ε)*(P.card:ℝ)≤(M.card:ℝ)}).toReal) ∧
    (∀G : {G : GraphInput n // ∃χ : Fin n→Bool,∀e∈G.edges,χ e.lo≠χ e.hi},
      1-δ≤(p.machine.successProbability G.val ε).toReal) :=
  (accuracy_specializes p.machine ε δ (fun G=>⟨result.matching G,result.approximation G⟩)).2

end MatchingPTAS
