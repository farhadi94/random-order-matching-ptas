import MatchingPTAS.ResourceSerialReplayRate
import MatchingPTAS.ResourceSerialCutDispatch
import MatchingPTAS.WeightPublicAccess

noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

private def stageRelative (rate : ℕ) (middle : Bool) : ℚ := if middle then 1/((rate:ℚ)-1) else 1/(rate:ℚ)

def chargedRequest {O I W} {τ : ℚ} (a : ProgramRecipe O I W τ) : Window a.K→Request
  | .mark g=>.random (a.spec g).initial
  | .reference g i|.degrees g i=>.random (stageRelative ((a.spec g).inverseRate i) false)
  | .candidates g i=>.random (stageRelative ((a.spec g).inverseRate i) true)
  | .close ..|.freeze ..=>.boundary

theorem scheduled_request {O I W} {τ : ℚ} (a : ProgramRecipe O I W τ) (w : Window a.K) (r : Request)
    (included : (w,r)∈a.schedule) : r=chargedRequest a w:=by
  have full:=(CausalCommandPlan.program_sublist I (priceSlots W τ) (fun j=>(a.spec j).stages)
    (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)).subset included
  obtain ⟨g,_,inGroup⟩:=List.mem_flatMap.mp full
  obtain first|last:=List.mem_append.mp inGroup
  · obtain mark|stage:=List.mem_append.mp first
    · cases List.mem_singleton.mp mark;rfl
    · obtain ⟨i,_,part⟩:=List.mem_flatMap.mp stage
      simp only [List.mem_cons,List.not_mem_nil,or_false] at part
      rcases part with e|e|e|e <;> cases e <;> rfl
  · cases List.mem_singleton.mp last;rfl

def stageRequestWords {k s M} (g : Fin k→Geometry) (T v : ℕ) (data : GeometryData g s M)
    (j : Fin k) (i : ℕ) (middle : Bool) :=
  let chosen:=readPublic (g j).stages i (fun e=>(incrementAndClock g T v data j e).result.2)
  let result:=quotaRateWord chosen.result middle
  WithGates.mk result.result (chosen.gates+result.gates)

theorem stage_request_words {k s M} (g : Fin k→Geometry) (T v : ℕ) (data : GeometryData g s M)
    (height : ∀j,(g j).stages≤T*v) (pos : 0<v) (j : Fin k) (i : ℕ) (middle : Bool) :
    let f:=clippedChance (stageRelative ((g j).inverseRate i) middle)
    let d:=rawClockBits s M T v
    let job:=stageRequestWords g T v data j i middle
    val job.result.1=f.num.toNat ∧ val job.result.2=f.den ∧ job.gates≤8*(T*v+1)*d+12*d:=by
  intro f d job
  let chosen:=readPublic (g j).stages i (fun e=>(incrementAndClock g T v data j e).result.2)
  obtain ⟨word,fee⟩:=read_public (g j).stages i (fun e=>(incrementAndClock g T v data j e).result.2)
  have value:val chosen.result=(g j).inverseRate i:=
    (congrArg val word).trans ((raw_clock g T v data height pos j _).2.2.trans (inverse_clamp (g j) i))
  have positive:0<val chosen.result:=value ▸ (rate_exponent g s M T v pos data height j i).1
  obtain ⟨num,den,cost⟩:=quota_rate_word chosen.result middle positive
  have bound:chosen.gates≤8*(T*v+1)*d:=fee.trans (by gcongr;exact height j)
  change val (quotaRateWord chosen.result middle).result.1=_ ∧ val (quotaRateWord chosen.result middle).result.2=_ ∧
    chosen.gates+(quotaRateWord chosen.result middle).gates≤_
  rw [cost]
  refine ⟨?_,?_,Nat.add_le_add_right bound _⟩
  · simpa only [f,stageRelative,value] using num
  · simpa only [f,stageRelative,value] using den

def markWordWidth {k} (p : Fin k→ℚ) := univ.sup (fun j=>(clippedChance (p j)).num.toNat+(clippedChance (p j)).den)+1

private def markLeaf {k} (p : Fin k→ℚ) (field : Bool) (z : ℕ) : Word (markWordWidth p) :=
  if h:z<k then
    let a:=clippedChance (p ⟨z,h⟩)
    fromNat (markWordWidth p) (if field then a.num.toNat else a.den)
  else zero _

def markRequestWord {k} (p : Fin k→ℚ) (field : Bool) (j : Fin k) :=
  readPublic k j.val (markLeaf p field)

theorem mark_request_word {k} (p : Fin k→ℚ) (field : Bool) (j : Fin k) :
    let a:=clippedChance (p j)
    let job:=markRequestWord p field j
    val job.result=(if field then a.num.toNat else a.den) ∧ job.gates≤8*(k+1)*markWordWidth p:=by
  intro a job
  have leq:=le_sup (f:=fun i=>(clippedChance (p i)).num.toNat+(clippedChance (p i)).den) (mem_univ j)
  have num:(if field then a.num.toNat else a.den)<markWordWidth p:=by
    dsimp [markWordWidth];dsimp only [a];split <;> omega
  obtain ⟨val_,size⟩:=read_public k j.val (markLeaf p field)
  refine ⟨?_,size⟩
  change val (readPublic k j.val (markLeaf p field)).result=_
  rw [val_,min_eq_left j.isLt.le]
  simpa [markLeaf,j.isLt,a] using fromNat_val (markWordWidth p) (if field then a.num.toNat else a.den)
    (num.trans (markWordWidth p).lt_two_pow_self)

end MatchingPTAS.Resources.Serial
