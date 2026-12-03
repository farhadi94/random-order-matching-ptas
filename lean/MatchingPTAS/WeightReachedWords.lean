import MatchingPTAS.WeightRouterStartupCost

noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall WeightBlocks

variable {W I : ℕ} {τ : ℚ} {t : TuningInput W τ}

def requestDigits : Request→ℕ×ℕ
  | .boundary=>(0,0)
  | .random q=>let p:=clippedChance q;(p.num.toNat,p.den)

private def pairWords {w} (f : WithGates (Word w×Word w)) : WithGates (ℕ×ℕ):=
  ⟨(val f.result.1,val f.result.2),f.gates⟩

def ScoreLayout.readCommand (p : ScoreLayout t I) (n v : ℕ) (w : Window (t.program I n scoreDen).K) :
    WithGates (ℕ×ℕ) :=
  let a:=t.program I n scoreDen
  let data:=literalGeometry t I n scoreDen p.data
  let mark:=fun j=>((t.program I 0 scoreDen).spec j).initial
  match w with
  | .mark g=>let x:=markRequestWord mark true g;let y:=markRequestWord mark false g
             ⟨(val x.result,val y.result),x.gates+y.gates⟩
  | .reference g i|.degrees g i=>pairWords (stageRequestWords a.spec p.stages v data g i false)
  | .candidates g i=>pairWords (stageRequestWords a.spec p.stages v data g i true)
  | .close ..|.freeze ..=>⟨(0,0),0⟩

theorem StartupTables.command {p : ScoreLayout t I} {P : Polynomial ℕ} (r : StartupTables p P)
    (n v : ℕ) (pos : 0<v) (height : ∀j,((t.program I n scoreDen).spec j).stages≤p.stages*v)
    (w : Window (t.program I n scoreDen).K) (req : Request) (real : (w,req)∈(t.program I n scoreDen).schedule) :
    (p.readCommand n v w).result=requestDigits req ∧ (p.readCommand n v w).gates≤P.eval v:=by
  rw [scheduled_request _ w req real]
  let a:=t.program I n scoreDen
  let data:=literalGeometry t I n scoreDen p.data
  let mark:=fun j=>((t.program I 0 scoreDen).spec j).initial
  have stage (g : Fin a.K) (i : ℕ) (middle : Bool) :
      let run:=stageRequestWords a.spec p.stages v data g i middle
      (pairWords run).result=requestDigits (.random (if middle then 1/(((a.spec g).inverseRate i:ℚ)-1)
        else 1/((a.spec g).inverseRate i:ℚ))) ∧ (pairWords run).gates≤P.eval v:=by
    intro run
    obtain ⟨x,y,work⟩:=stage_request_words a.spec p.stages v data height pos g i middle
    refine ⟨Prod.ext x y,work.trans ((Nat.le_add_left ..).trans (r.lookups v))⟩
  cases w with
  | mark g=>
    obtain ⟨x,xb⟩:=mark_request_word mark true g
    obtain ⟨y,yb⟩:=mark_request_word mark false g
    have val_:((t.program I n scoreDen).spec g).initial=mark g:=(same_geometry t I n scoreDen g).2.2.2.1
    constructor
    · change (val (markRequestWord mark true g).result,val (markRequestWord mark false g).result)=
        ((clippedChance ((t.program I n scoreDen).spec g).initial).num.toNat,(clippedChance ((t.program I n scoreDen).spec g).initial).den)
      rw [val_];exact Prod.ext x y
    · apply (Nat.add_le_add xb yb).trans
      apply le_trans _ (r.lookups v)
      unfold ScoreLayout.accessWidth;dsimp only [mark];ring_nf;omega
  | reference g i=>exact stage g i false
  | candidates g i=>exact stage g i true
  | degrees g i=>exact stage g i false
  | close g i=>exact ⟨rfl,Nat.zero_le _⟩
  | freeze g i=>exact ⟨rfl,Nat.zero_le _⟩

theorem StartupTables.replay {p : ScoreLayout t I} {P : Polynomial ℕ} (r : StartupTables p P)
    (n cap v : ℕ) (unit : Record n→ℕ) (pos : 0<v)
    (height : ∀j,((t.program I n scoreDen).spec j).stages≤p.stages*v)
    (g : Fin (t.program I n scoreDen).K) (i : ℕ) :
    let a:=t.program I n scoreDen
    let data:=literalGeometry t I n scoreDen p.data
    let q:=clippedChance ((a.code (cap:=cap) unit).referenceRate g i)
    let job:=replayRateWords a.spec p.stages v data g i
    val job.result.1=q.num.toNat ∧ val job.result.2=q.den ∧ job.gates≤P.eval v:=by
  intro a data q job
  obtain ⟨num,den,cost⟩:=replay_rate_words (cap:=cap) a unit p.stages v data height pos g i
  exact ⟨num,den,cost.trans ((Nat.le_add_left ..).trans (r.lookups v))⟩

theorem StartupTables.cut {b n cap v N tries held peak guard : ℕ} {t : TuningInput (b^b) τ}
    {p : ScoreLayout t I} {P : Polynomial ℕ} (r : StartupTables p P)
    {start step} (copy : AllocatedChild (t.program I n scoreDen) n cap b v N tries held peak guard start step)
    {mem} {engine : ScoreCertificate copy.machine mem} (same : p.Installed engine)
    (j : Fin (t.program I n scoreDen).K) (i : ℕ) (req : Request) :
    let a:=t.program I n scoreDen
    let g:=(a.code (n:=n) (cap:=cap) copy.machine.units).group j
    let job:=readPublic (a.spec g).stages i (copy.machine.limit j)
    (Window.close g i,req)∈a.schedule → job.result=copy.machine.limit j i ∧ job.gates≤P.eval v:=by
  intro a g job selected
  have st : ∀j,(a.spec j).stages≤p.stages*v:=fun j=>(engine.stages j).trans_eq same.stages
  obtain ⟨eq,_⟩:=prepaid_closes copy.machine p.stages p.grid p.round st same.registerWidth
  refine ⟨eq j i req selected,((read_public (a.spec g).stages i (copy.machine.limit j)).2.trans ?_).trans (r.lookups v)⟩
  unfold ScoreLayout.accessWidth
  dsimp only
  have w:=same.registerWidth
  rw [w]
  have s:=Nat.mul_le_mul_right (p.grid*v^2+2+p.round*v) (Nat.mul_le_mul_left 8 (Nat.add_le_add_right (st g) 1))
  omega

end MatchingPTAS.Resources.Serial
