import MatchingPTAS.ResourceSerialStage
import MatchingPTAS.ResourceSerialUnique
import MatchingPTAS.ResourceSerialCallback
import MatchingPTAS.ResourceActualScore

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def rootPolynomial (g : ScoreKernel) (j : ℕ) : ℚ := if h : j<g.support+1 then g.polynomialValues[j] else 0

def rootCircuit {n a} (ids : n≤2^a) (g : ScoreKernel) (rows : List (Record n)) (x : Fin n) (w l : ℕ)
    (test : Finset (Edge n)→WithGates Bool) :=
  let labels:=uniqueEdges ids (rows.map Record.edge)
  let near:=rootRows ids labels.result x g.radius
  let score:=stageRows near.result g.support g.inner g.common l (rootPolynomial g) test (fromNat w g.d)
  (score.1,labels.gates+near.gates+score.2)

def rootGates (n cap a R D l H w : ℕ) :=
  cap^2*(6*a)+(R*(cap*(4*(n*(3*a))+1))+cap*(2*(n*(3*a))+1))+
    (D+1)*((cap+1)^D*(positionGates cap D l H w D+5*w))

theorem co_local {n m} (labels : Fin m→Edge n) (pol : ℕ→ℚ) (f h : Finset (Edge n)→Bool)
    (D K C a d : ℕ) (agree : ∀S,S.card≤D→f S=h S) :
    stageCounter labels (tableCoeff pol (fun s=>if f s then 1 else 0) K) D C a d=
      stageCounter labels (tableCoeff pol (fun s=>if h s then 1 else 0) K) D C a d := by
  unfold stageCounter;apply Finset.sum_congr rfl;intro j hj
  rw [patternScan_eq,patternScan_eq];apply Finset.sum_congr rfl;intro S hs
  have bound : (S.image labels).card≤D:=(Finset.card_image_le.trans_eq ((Finset.mem_powersetCard.mp hs).2)).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have same:=coefficient_local pol (fun s=>if f s then 1 else 0) (fun s=>if h s then 1 else 0) K (S.image labels)
    (fun U sub=>by rw [agree U ((Finset.card_le_card sub).trans bound)])
  rw [same]

theorem root_circuit (P : Polynomial ℚ) (K C : ℕ) :
    ∃A : ℕ,0<A ∧ ∀{n cap a} (ids:n≤2^a) (g : ScoreKernel) (rows : List (Record n)) (x : Fin n)
      (w l H : ℕ) (test : Finset (Edge n)→WithGates Bool) (answer : Finset (Edge n)→Bool)
      (_menu : g.inner=K ∧ g.common=C ∧ g.a=1)
      (_poly : ∀j≤g.support,rootPolynomial g j=P.eval (j:ℚ))
      (_constants : ∀r∈tableLeaves (rootPolynomial g) g.support,bounded l (wire (.lit r)))
      (_eq : ∀S,S.card≤g.support→(test S).result=answer S)
      (_jobs : ∀S,S.card≤g.support→(test S).gates≤H)
      (_rows : rows.length≤cap) (_indices : cap<2^w) (_rateLo : 1≤g.d) (_rateHi : g.d<2^w)
      (_fit : (cap+1)^g.support*(A*g.d^g.support)<2^w),
      let score:=rootCircuit ids g rows x w l test
      g.increment*((score.1:ℚ)/g.common/g.candidate)=g.integerScore x rows answer ∧
      score.2≤rootGates n cap a g.radius g.support l H w := by
  obtain ⟨A,pa,each⟩:=stage_rows P K C
  refine ⟨A,pa,?_⟩
  intro n cap a ids g rows x w l H test answer menu poly constants eq jobs fit idx rateLo rateHi space score
  obtain ⟨inner,common,one⟩:=menu
  let labels:=uniqueEdges ids (rows.map Record.edge)
  let near:=rootRows ids labels.result x g.radius
  let job:=stageRows near.result g.support K C l (rootPolynomial g) test (fromNat w g.d)
  obtain ⟨le,lc⟩:=unique_edges ids (rows.map Record.edge)
  change labels.result=_ at le;change labels.gates≤_ at lc
  have length : labels.result.length≤cap:=by
    rw [le];exact (List.dedup_sublist _).length_le.trans (by simpa using fit)
  obtain ⟨ne,nc,ns⟩:=root_rows ids labels.result x g.radius
  change near.result=_ at ne;change near.gates≤_ at nc;change near.result.length≤_ at ns
  have nfit := ns.trans length
  obtain ⟨semantic,work⟩:=each near.result g.support l H (rootPolynomial g) test (fromNat w g.d) poly jobs constants
    (by simpa [fromNat_val w g.d rateHi] using rateLo) (nfit.trans_lt idx) (by
      rw [fromNat_val _ _ rateHi];apply lt_of_le_of_lt _ space;gcongr)
  change job.1=_ at semantic;change job.2≤_ at work
  rw [fromNat_val _ _ rateHi,co_local near.result.get _ (fun s=>(test s).result) answer g.support K C 1 g.d eq] at semantic
  constructor
  · change g.increment*((((stageRows ..).1:ℤ):ℚ)/g.common/g.candidate)=_
    rw [inner,common]
    change g.increment*((job.1:ℚ)/C/g.candidate)=_
    rw [semantic,ne,le]
    simp only [ScoreKernel.integerScore,inner,common,one,Nat.cast_one,one_pow,mul_one]
    rfl
  · have lcost : labels.gates≤cap^2*(6*a):=lc.trans (by simp only [List.length_map];gcongr)
    have ncost : near.gates≤g.radius*(cap*(4*(n*(3*a))+1))+cap*(2*(n*(3*a))+1):=nc.trans (by gcongr)
    change labels.gates+near.gates+(stageRows near.result g.support g.inner g.common l (rootPolynomial g) test (fromNat w g.d)).2≤_
    rw [inner,common]
    apply Nat.add_le_add (Nat.add_le_add lcost ncost)
    apply work.trans
    unfold positionGates;gcongr

end MatchingPTAS.Resources.Serial
