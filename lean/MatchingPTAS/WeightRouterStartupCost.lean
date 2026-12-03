import MatchingPTAS.WeightShiftedChildBudget
import MatchingPTAS.WeightCommandWords
import MatchingPTAS.ResourceSerialStartupReceipt

noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall UnknownLength Finset WeightBlocks
variable {W I : ℕ} {τ : ℚ} {t : TuningInput W τ}

def ScoreLayout.countStage (_p : ScoreLayout t I) (width : Fin (t.program I 0 scoreDen).K→ℕ)
    (digits : Fin (t.program I 0 scoreDen).K→PositiveRatio) (n v : ℕ) (j : Fin (t.program I 0 scoreDen).K) :=
  let w:=width j*v
  let design:=(t.innerAt I (coords j).1 ((coords j).2.1.val-1)).design
  if (coords j).2.1.val=0 then WithGates.mk (zero (w+1)) 0 else
    stageCount (fromNat w n) (fromNat w (digits j).top) (fromNat w (digits j).bot) (fromNat w design.k)

def ScoreLayout.imageWidth (p : ScoreLayout t I) (w v : ℕ) :=
  let k:=(t.program I 0 scoreDen).K
  publicImageBits k (max p.stages p.height*v) (wordBits (p.stages*v+1)) (p.rateWidth*v^2+1)
    (p.grid*v^2+2+p.round*v) (p.scaleWidth*v) ((2*(p.base+p.base*(p.stages+1)*p.order+1)+1)*v) (w*v+1)

def ScoreLayout.makeCost (p : ScoreLayout t I) (v : ℕ) :=
  publicWork (t.program I 0 scoreDen).K p.base p.order p.stages p.height p.common p.grid p.round v

def ScoreLayout.accessWidth (p : ScoreLayout t I) (v : ℕ) :=
  let k:=(t.program I 0 scoreDen).K
  let mark:=markWordWidth (fun j=>((t.program I 0 scoreDen).spec j).initial)
  let out:=p.grid*v^2+2+p.round*v
  let d:=rawClockBits p.base p.order p.stages v
  16*(k+1)*mark+8*(p.stages*v+1)*out+(8*(p.stages*v+1)*d+12*d)

private theorem access_width_poly (p : ScoreLayout t I) : PolyCost p.accessWidth:=by
  change PolyCost (fun v=>p.accessWidth v)
  dsimp only [ScoreLayout.accessWidth,rawClockBits];polycost

structure StartupTables (p : ScoreLayout t I) (P : Polynomial ℕ) where
  width : Fin (t.program I 0 scoreDen).K→ℕ
  digits : Fin (t.program I 0 scoreDen).K→PositiveRatio
  lookups : ∀v,p.accessWidth v≤P.eval v
  computed : ∀n v, 0<n → 0<v → n≤2^v → (∀j,((t.program I n scoreDen).spec j).stages≤p.stages*v) →
    (∀j,val (p.countStage width digits n v j).result=((t.program I n scoreDen).spec j).stages) ∧
      (∑j,((p.countStage width digits n v j).gates+(width j*v+1)))+
        (p.imageWidth (univ.sup width) v+p.makeCost v)+p.accessWidth v≤P.eval v

theorem ScoreLayout.setup_polynomial (p : ScoreLayout t I) : ∃P,Nonempty (StartupTables p P):=by
  obtain ⟨C,q,P,cost⟩:=configured_setup t I p.base p.order p.stages p.height p.common p.grid p.round p.rateWidth
  obtain ⟨R,word⟩:=access_width_poly p
  refine ⟨P+R,⟨⟨C,q,fun v=>(word v).trans (by simp),?_⟩⟩⟩
  intro n v hn hv ids stages
  have a:=cost n v hn hv ids stages
  exact ⟨a.1,(Nat.add_le_add a.2 (word v)).trans_eq (Polynomial.eval_add ..).symm⟩

/-- The actual public table format has a lossless encoding in the
persistent header charged on every child transition. -/
theorem StartupTables.encode {p : ScoreLayout t I} {P : Polynomial ℕ} (r : StartupTables p P)
    (n v : ℕ) (hn : 0<n) (hv : 0<v) (ids : n≤2^v)
    (st : ∀j,((t.program I n scoreDen).spec j).stages≤p.stages*v) :
    let k:=(t.program I 0 scoreDen).K
    let S:=max p.stages p.height*v
    let u:=wordBits (p.stages*v+1)
    let rate:=p.rateWidth*v^2+1
    let out:=p.grid*v^2+2+p.round*v
    let scale:=p.scaleWidth*v
    let inc:=(2*(p.base+p.base*(p.stages+1)*p.order+1)+1)*v
    let count:=univ.sup r.width*v+1
    Nonempty (PublicImage k S u rate out scale inc count ↪ Fin (2^(P.eval v))):=by
  intro k S u rate out scale inc count
  let code:=publicImageCodec k S u rate out scale inc count
  have total:=(r.computed n v hn hv ids st).2
  have paid:=(Nat.le_add_right _ _).trans total
  have fit : p.imageWidth (univ.sup r.width) v≤P.eval v:=
    (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans paid)
  exact ⟨(Function.Embedding.mk code.put code.inj).trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) fit))⟩

/-- The same header can additionally retain both literal mark-rate banks.
Here core can be the complete publicImageCodec used above. -/
theorem StartupTables.encode_marks {p : ScoreLayout t I} {P : Polynomial ℕ} (r : StartupTables p P)
    (n v : ℕ) (hn : 0<n) (hv : 0<v) (ids : n≤2^v)
    (st : ∀j,((t.program I n scoreDen).spec j).stages≤p.stages*v)
    {σ : Type} (core : Codec σ (p.imageWidth (univ.sup r.width) v)) :
    let k:=(t.program I 0 scoreDen).K
    let mark:=markWordWidth (fun j=>((t.program I 0 scoreDen).spec j).initial)
    let u:=wordBits (k+1)
    Nonempty ((σ × (ROM mark u × ROM mark u)) ↪ Fin (2^(P.eval v))):=by
  intro k mark u
  let marks:=(romCodec mark u).pair (romCodec mark u)
  let code:=core.pair marks
  have gates:=r.computed n v hn hv ids st
  have rows:2^u≤2*(k+1):=(wordBounds (k+1) (by omega)).2
  have width:=Nat.mul_le_mul_left mark rows
  have fitMark:mark*2^u+mark*2^u≤p.accessWidth v:=by
    apply le_trans _ (show 16*(k+1)*mark≤p.accessWidth v by
      dsimp only [ScoreLayout.accessWidth,k,mark];omega)
    nlinarith only [width,Nat.zero_le ((k+1)*mark)]
  have silent:p.imageWidth (univ.sup r.width) v+mark*2^u+mark*2^u≤P.eval v:=by
    apply le_trans _ gates.2
    omega
  have fit:p.imageWidth (univ.sup r.width) v+(mark*2^u+mark*2^u)≤P.eval v:=by omega
  exact ⟨(Function.Embedding.mk code.put code.inj).trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) fit))⟩

/-- The installed program's actual initialization gates and persistent
public tables fit a single allowance charged by the routed child. -/
theorem StartupTables.actual {b n cap v N tries held peak guard : ℕ}
    {t : TuningInput (b^b) τ} {p : ScoreLayout t I} {P : Polynomial ℕ} (r : StartupTables p P)
    {start : PMF (MeteredChild (ClockPC (Window (t.program I n scoreDen).K) ×
      Option (Frame n (t.program I n scoreDen).K cap (t.program I n scoreDen).B)))}
    {step : (ClockPC (Window (t.program I n scoreDen).K) × Option (Frame n (t.program I n scoreDen).K cap
      (t.program I n scoreDen).B)) → Record n → PMF (MeteredChild (ClockPC (Window (t.program I n scoreDen).K) ×
      Option (Frame n (t.program I n scoreDen).K cap (t.program I n scoreDen).B)))}
    (copy : AllocatedChild (t.program I n scoreDen) n cap b v N tries held peak guard start step)
    {mem} {score : ScoreCertificate copy.machine mem} (same : p.Installed score)
    (G : GraphInput n) (ints : IntegerInput G (b^b)) (hn : 0<n) (pos : 0<v) (digits : n≤2^v) :
    let data:=literalGeometry t I n scoreDen p.data
    let setup:=startupWork copy.machine p.stages p.height p.common data
    (∑j,((p.countStage r.width r.digits n v j).gates+(r.width j*v+1)))+
      (p.imageWidth (univ.sup r.width) v+setup)≤P.eval v:=by
  intro data setup
  have count : ∀j,((t.program I n scoreDen).spec j).stages≤p.stages*v:=fun j=>(score.stages j).trans_eq same.stages
  have q:=startup_work copy.machine (GoodLabel G (b^b)) copy.costGrid copy.rootCost (copy.model G ints)
    p.stages p.height p.common p.grid p.round data pos count same.stageCount same.commonBound
    (by simpa only [copy.codeUnits] using score.grid) same.registerWidth
  exact (Nat.add_le_add_left (Nat.add_le_add_left q _) _).trans ((Nat.le_add_right _ _).trans (r.computed n v hn pos digits count).2)

end MatchingPTAS.Resources.Serial
