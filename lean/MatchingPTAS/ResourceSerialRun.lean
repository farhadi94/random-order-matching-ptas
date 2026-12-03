import MatchingPTAS.ResourceSerialEOF
import MatchingPTAS.ResourceSerialUnits
import MatchingPTAS.ResourceSerialBoundaries
import MatchingPTAS.ResourceSerialTree
import MatchingPTAS.ResourceEntireTree
import MatchingPTAS.ResourceScratchPool
import MatchingPTAS.ResourceActualScore
import MatchingPTAS.ResourceSerialChoose

/-! # A single path ledger for implemented gates
On any prescribed chronological trace this totals the retry comparisons, BFS comparisons
and signed counter additions at every actual live training root, and the weighted search at
EOF. Individual coefficient, routing, and register-management costs have separate ledgers;
an uncharged continuation of the physical coin tree is never treated as a one-gate operation. -/
namespace MatchingPTAS.Resources.Serial
open CausalCall LocalPatterns
variable {n k cap b v : ℕ}

noncomputable def cursorBound (P : Polynomial ℚ) (K C : ℕ) := Classical.choose (scored_root P K C)

def rootWork (ids : n≤2^v) (g : ScoreKernel) (rows : List (Record n)) (u : Fin n)
    (answer : Finset (Edge n)→Bool) (w : ℕ) :=
  let pol := fun j=>if h : j<g.support+1 then g.polynomialValues[j] else 0
  scoredRoot ids rows u g.radius g.support g.inner g.common g.d w pol answer

theorem physical_score (ids : n≤2^v) (g : ScoreKernel) (rows : List (Record n))
    (u : Fin n) (answer : Finset (Edge n)→Bool) (w : ℕ) (P : Polynomial ℚ)
    (one : g.a=1) (pos : 1≤g.d) (fit : rows.length≤cap)
    (tables : ∀j : Fin (g.support+1),g.polynomialValues[j.val]=P.eval (j.val:ℚ))
    (prec : (cap+1)^g.support*(cursorBound P g.inner g.common*g.d^g.support)<2^w) :
    let r:=rootWork ids g rows u answer w
    g.increment*((((r.1:ℚ)/(g.common:ℚ))/g.candidate))=g.integerScore u rows answer ∧
    r.2≤trainingCost n cap v g.radius g.support w := by
  let pol := fun j=>if h : j<g.support+1 then g.polynomialValues[j] else 0
  have tab : ∀j≤g.support,pol j=P.eval (j:ℚ):=by
    intro j hj; simpa [pol,hj] using tables ⟨j,Nat.lt_succ_of_le hj⟩
  obtain ⟨eq,cost⟩:=(Classical.choose_spec (scored_root P g.inner g.common)) ids rows u g.radius g.support g.d w pol answer tab pos fit prec
  refine ⟨?_,cost⟩
  simp only [rootWork,ScoreKernel.integerScore,one,Nat.cast_one,one_pow,mul_one]
  simpa only [pol,one,Nat.cast_one,one_pow,mul_one] using
    congrArg (fun x : ℤ=>g.increment*((x:ℚ)/g.common/g.candidate)) eq

def eofWork (ids : n≤2^v) (code : CopyCode n k cap b) (s : Frame n k cap b) (u : ℕ) :=
  let bank : Bank n k cap:=fun j=>s.boxes[j.val]
  solveArchive ids bank CausalCall.inputUnits u code.radius (retainedGraph bank) (code.weightBound*n) ∅ 0

theorem physical_eof (ids : n≤2^v) (code : CopyCode n k cap b) (s : Frame n k cap b)
    (G : GraphInput n) (integer : WeightBlocks.IntegerInput G code.weightBound)
    (units : code.units=CausalCall.inputUnits)
    (seen : ∀r∈retained (fun j : Fin k=>s.boxes[j.val]),r∈G.records)
    (u : ℕ) (fits : code.radius^2*code.weightBound<2^u) :
    let r:=eofWork ids code s u
    r.result=unpackFrame code s ∧
    r.gates≤code.weightBound*n*(((n+1)^code.radius+1)*probeGates n k cap v u code.radius (2*k*cap)) := by
  let bank : Bank n k cap:=fun j=>s.boxes[j.val]
  have sz:(retainedGraph bank).card≤2*k*cap:=
    (Finset.card_le_card (permanent_pool s)).trans ((List.toFinset_card_le _).trans (pool_length s))
  have t:=solve_archive ids bank inputUnits u code.weightBound code.radius _ _ ∅ sz (Finset.empty_subset _)
    (code.weightBound*n) 0 (known_units_bound G _ integer bank seen) fits
  simpa only [eofWork,unpackFrame,units,Nat.zero_add,bank] using t

/-- A path may use different kernels, public data, and root answers at every
window. The size/no-overflow requirements concern only the geometrically
scheduled scalar parameters; there is no assumption on the local predicate. -/
theorem path_work {c retry : ℕ} (ids : n≤2^v) (code : CopyCode n k cap b)
    (guard : Frame n k cap b→Bool) (colors : CoinPlan (Vector (Finset (Fin n)) b) c)
    (ss : List (Window k×Request)) (xs : List (Record n)) (tape : WordTape retry)
    (coinBits : ℕ) (width : (physicalTree code guard colors ss xs).widthBound coinBits)
    (windows : List (Window k×ℕ)) (same : windows.length=ss.length)
    (state : ℕ→Frame n k cap b) (s : Frame n k cap b)
    (kernel : Fin k→ℕ→ScoreKernel)
    (pol : Fin k→ℕ→Polynomial ℚ)
    (answer : ℕ→Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool)
    (w H : ℕ)
    (sched : ∀j i, let g:=kernel j i
      g.a=1 ∧ 1≤g.d ∧ (∀z : Fin (g.support+1),g.polynomialValues[z.val]=(pol j i).eval (z.val:ℚ)) ∧
      (cap+1)^g.support*(cursorBound (pol j i) g.inner g.common*g.d^g.support)<2^w ∧
      trainingCost n cap v g.radius g.support w≤H)
    (G : GraphInput n) (integer : WeightBlocks.IntegerInput G code.weightBound)
    (units : code.units=inputUnits) (seen : ∀r∈retained (fun j : Fin k=>s.boxes[j.val]),r∈G.records)
    (u : ℕ) (fits : code.radius^2*code.weightBound<2^u) :
    let tree:=physicalTree code guard colors ss xs
    let lottery:=serialTree tree tape 0 0
    let last:=eofWork ids code s u
    let charges:=fun z j i rs x=>(rootWork ids (kernel j i) rs x (answer z j i rs x) w).2
    let scores:=(((blockTrace windows xs).zipIdx).map (fun p=>billOp code (state p.2) (charges p.2) p.1)).sum
    lottery.1=tapeResult tree tape 0 ∧ last.result=unpackFrame code s ∧
    lottery.2+scores+last.gates≤
      treeBudget xs.length ss.length k cap c*(retry*(2*(6*(coinBits+1)+1)))+
      ss.length*(k*(n*H))+code.weightBound*n*(((n+1)^code.radius+1)*probeGates n k cap v u code.radius (2*k*cap)) := by
  intro tree lottery last charges scores
  obtain ⟨coins,cc⟩:=serial_tree_cost tree tape 0 0 coinBits width
  obtain ⟨out,oc⟩:=physical_eof ids code s G integer units seen u fits
  have chargeFit : ∀z j i rs x,rs.length≤cap→charges z j i rs x≤H:=by
    intro z j i rs x rc
    obtain ⟨one,pos,tab,prec,bound⟩:=sched j i
    exact (physical_score ids (kernel j i) rs x (answer z j i rs x) w (pol j i) one pos rc tab prec).2.trans bound
  have sc:=chronological_bill code windows xs state charges H chargeFit
  rw [same] at sc
  change lottery.2≤0+_ at cc
  exact ⟨coins,out,Nat.add_le_add (Nat.add_le_add (by simpa only [Nat.zero_add] using cc) sc) oc⟩

end MatchingPTAS.Resources.Serial
