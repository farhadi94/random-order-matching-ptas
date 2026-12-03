import MatchingPTAS.ResourceSerialFinalChild
import MatchingPTAS.WeightPreparedStream
import MatchingPTAS.WeightReaderImage
import MatchingPTAS.WeightPublicAccess

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Resources.Serial UnknownLength WeightBlocks

/-- Move the extra confidence bit used by the wrapper and the capped
retry count into polynomials chosen before the stream parameters. -/
theorem calibrated_known_budgets {b : ℕ} {τ : ℚ} (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Q : ℕ,∃layout : ScoreLayout t I,∀(startup : Polynomial ℕ) K,∃space time : Polynomial ℕ,∀n h guard N tries,
    0<n → Q≤guard → N≤n^2 → tries≤K*logBudget n (h+1) →
    let Λ:=logBudget n h
    let A:=t.fairLabeled I n (h+1) guard N tries inputUnits
    ∃r : ChildReader A,RoutedChild (b:=b) A r.resident r.start r.step (n*space.eval Λ)
      (time.eval (n+Λ+1)) (n*space.eval Λ) ∧
      ∃raw : ChildReader A,r=fundPublic raw (startup.eval (logBudget n (h+1))) (fixedAccessCount n (t.program I n scoreDen).K
        (t.capacity I n) (t.program I n scoreDen).B (t.program I n scoreDen).schedule.length N tries*startup.eval (logBudget n (h+1))) ∧
      ∃old peak:ℕ,∃setup : AllocatedChild (t.program I n scoreDen) n (t.capacity I n) b (logBudget n (h+1))
        N tries old peak (guard*(logBudget n (h+1))^2) raw.start raw.step,
        ∃mem : ℕ,∃engine : ScoreCertificate setup.machine mem,layout.Installed engine:=by
  obtain ⟨Q,layout,work,held,temp,ready⟩:=certified_fair_child_layout b t I
  refine ⟨Q,layout,?_⟩
  intro extra K
  let X:=Polynomial.X (R:=ℕ)
  let old:=held+temp+Polynomial.C K*X+2
  obtain ⟨move,access⟩:=public_access_polynomial t I K extra
  let head:=old+extra+extra+extra
  let room:=head.comp (2*X)
  let run:=move+(extra.comp (2*X)+work.comp (Polynomial.C (2*K+4)*X))
  refine ⟨room,run,?_⟩
  intro n h guard N tries hn hg hor htry Λ A
  let l:=logBudget n (h+1)
  let x:=n+Λ+1
  obtain ⟨start,step,paid,setup,engine,cfg⟩:=ready K n (h+1) guard N tries hn hg hor htry
  let r:ChildReader A:=⟨fun _=>n*held.eval l,start,step⟩
  let a:=t.program I n scoreDen
  let visits:=fixedAccessCount n a.K (t.capacity I n) a.B a.schedule.length N tries
  let service:=visits*extra.eval l
  let q:=fundPublic r (extra.eval l) service
  have withTables:=fund_public A r _ _ _ (extra.eval l) service paid
  have lc:l≤2*Λ:=by dsimp [l,Λ,logBudget];omega
  have hi:head.eval l≤room.eval Λ:=by simpa [room,X] using polys_mono head lc
  have scaled : extra.eval l≤n*extra.eval l:=Nat.le_mul_of_pos_left _ hn
  have old0 : held.eval l≤old.eval l:=by simp [old];omega
  have haveRoom : extra.eval l+n*held.eval l≤n*room.eval Λ:=by
    apply le_trans _ (Nat.mul_le_mul_left _ hi)
    have g:=Nat.mul_le_mul_left n old0
    change _≤n*(old+extra+extra+extra).eval l
    simp only [Polynomial.eval_add,Nat.mul_add];omega
  have roomFit:extra.eval l+(extra.eval l+max (extra.eval l) (n*old.eval l))≤n*room.eval Λ:=by
    apply le_trans _ (Nat.mul_le_mul_left _ hi)
    change _≤n*(old+extra+extra+extra).eval l
    simp only [←Nat.add_max_add_left]
    simp only [Polynomial.eval_add,Nat.mul_add];omega
  have tx:n+l+tries+1≤(2*K+4)*x:=by
    change tries≤K*l at htry
    have lim:=Nat.mul_le_mul_left K lc
    dsimp [x];nlinarith only [lim,htry,lc,Nat.zero_le (K*n),Nat.zero_le K,Nat.zero_le n,Nat.zero_le Λ]
  have ex:l≤2*x:=lc.trans (Nat.mul_le_mul_left _ (by dsimp[x];omega))
  have svc:service≤move.eval x:=access n h N tries hn hor htry
  have tw:service+(extra.eval l+work.eval (n+l+tries+1))≤run.eval x:=by
    simpa [run,X] using Nat.add_le_add svc (Nat.add_le_add (polys_mono extra ex) (polys_mono work tx))
  exact ⟨q,withTables.enlarge A q haveRoom tw roomFit,r,rfl,_,_,setup,_,engine,cfg⟩

/-- The stream budget with the concrete bounded-bit integer machine
installed. Its minimum guard width is chosen before the retry constant. -/
theorem calibrated_stream_budget {b : ℕ} {τ : ℚ} (hb : 20≤b) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Q : ℕ,∃_layout : ScoreLayout t I,∀(_startup : Polynomial ℕ) K,∃bankSpace bankTime space time : Polynomial ℕ,∀n h guard short terminal tries,
    0<n → Q≤guard → tries≤K*logBudget n (h+1) →
    let Λ:=logBudget n h
    let T:=publicThreshold t I n (h+1) b (t.errorCount I)
    let A:=routedFairChild t hb I n h guard T short terminal tries
    let S:=n*bankSpace.eval Λ
    ∃r : ChildReader A,RoutedChild (b:=b) A r.resident r.start r.step S (bankTime.eval (n+Λ+1)) S ∧
    ∀B (G : GraphInput n), (∀y∈G.records,recordBound B y) →
    ∀(xs : List (Record n)),(∀y∈xs,y∈G.records) → xs.length≤n*n →
      let M:=orderedMachine (by omega : 1<b) A r.resident r.start r.step
      let fixed:=routeStorage b B n
      let init:=PMF.pure (⟨emptyDirectory b A.core.State,fixed,0,fixed⟩ : MeteredChild _)
      let run:=meteredRead M init (billedDispatch (by omega : 1<b) A B S r.resident r.start r.step) xs
      run.map MeteredChild.value=M.read M.start xs ∧
        childLimit run (n*(B+Λ)*space.eval Λ) (time.eval (n+B+Λ+1)) (n*(B+Λ)*space.eval Λ):=by
  obtain ⟨Q,layout,next⟩:=calibrated_known_budgets t I
  refine ⟨Q,layout,?_⟩
  intro startup K
  obtain ⟨one,cost,known⟩:=next startup K
  obtain ⟨s,w,pk,tm,all⟩:=prepared_stream_budget hb t I one cost
  refine ⟨s,w,pk,tm,?_⟩
  intro n h guard short terminal tries hn hg tr
  apply all n h hn guard short terminal tries
  intro N len
  obtain ⟨r,paid,_⟩:=known n h guard N tries hn hg len tr
  exact ⟨r,paid⟩

end MatchingPTAS.CausalCall
