import MatchingPTAS.WeightRouterPaidDispatch
import MatchingPTAS.WeightRouterChildResources
import MatchingPTAS.ResourceInputFractions

/-! A boundary marker after a unary word of length w records the largest input
width encountered so far. Advancing the two cursors together and copying the
remaining tail constructs their maximum in linear space and work. -/
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources Resources.Serial

def widthHeader (w:ℕ) := List.replicate w true ++ [false]

theorem width_header_bits (w:ℕ) : (widthHeader w).length=w+1 := by simp [widthHeader]

def widenSeen : ℕ→ℕ→WithGates ℕ
  | 0,y=>⟨y,y+1⟩
  | x+1,0=>⟨x+1,x+2⟩
  | x+1,y+1=>let z:=widenSeen x y; ⟨z.result+1,z.gates+4⟩

theorem widen_seen (x y : ℕ) :
    (widenSeen x y).result=max x y ∧ (widenSeen x y).gates≤4*(x+y+1) := by
  induction x generalizing y with
  | zero=>simp [widenSeen]
  | succ x ih=>cases y with
    | zero=>simp [widenSeen]
    | succ y=>obtain ⟨value,bill⟩:=ih y
              simp only [widenSeen,value,Nat.succ_max_succ]
              exact ⟨trivial,by omega⟩

/-- Both the old and the replacement register arrays may be copied.
The width header, input markers and temporary comparison workspace are
charged on the actual step that reads the record. -/
def seenArrival (oldWidth inputWidth : ℕ) (prior : MeteredChild α) (step : MeteredChild β) : MeteredChild β :=
  let width:=widenSeen oldWidth inputWidth
  let buffers:=2*(prior.stored+step.stored+1)
  let headers:=width.gates+4*(oldWidth+inputWidth+2)
  ⟨step.value,step.stored+width.result+1,prior.work+step.work+buffers+headers,
    max prior.peak (prior.stored+step.peak+step.stored+headers)⟩

def seenStart (z : MeteredChild α) : MeteredChild α:=
  ⟨z.value,z.stored+1,z.work,z.peak+1⟩

def priceVolume (z : MeteredChild α) := max z.peak z.stored

structure WidthLedger (B m : ℕ) (actual fixed : MeteredChild α) : Prop where
  value : actual.value=fixed.value
  stored : actual.stored≤fixed.stored+B+1
  work : actual.work≤fixed.work+32*m*(priceVolume fixed+B+1)
  peak : actual.peak≤32*(priceVolume fixed+B+1)

structure LowerPrice (actual fixed : MeteredChild α) : Prop where
  value : actual.value=fixed.value
  stored : actual.stored≤fixed.stored
  work : actual.work≤fixed.work
  peak : actual.peak≤fixed.peak

theorem WidthLedger.start {a f : MeteredChild α} (cheaper : LowerPrice a f) (B : ℕ) :
    WidthLedger B 0 (seenStart a) f := by
  obtain ⟨same,st,w,pk⟩:=cheaper
  refine ⟨same,by dsimp [seenStart];omega,by simpa [seenStart] using w,?_⟩
  change a.peak+1≤32*(max f.peak f.stored+B+1)
  omega

theorem WidthLedger.arrive {B m w input : ℕ} (hist : w≤B) (fits : input≤B)
    {a f : MeteredChild α} {s t : MeteredChild β} (old : WidthLedger B m a f)
    (fresh : LowerPrice s t) :
    WidthLedger B (m+1) (seenArrival w input a s) (followChild f t) := by
  obtain ⟨wa,gate⟩:=widen_seen w input
  obtain ⟨_,oldS,oldW,oldP⟩:=old
  obtain ⟨same,S,W,P⟩:=fresh
  let H:=priceVolume (followChild f t)
  have o : priceVolume f≤H:=by dsimp [H,priceVolume,followChild];omega
  have fi : f.stored≤H:=by dsimp [H,priceVolume,followChild];omega
  have ts : t.stored≤H:=by dsimp [H,priceVolume,followChild];omega
  have tp : f.stored+t.peak≤H:=by dsimp [H,priceVolume,followChild];omega
  have prev:=oldW.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (32*m) (by omega : priceVolume f+B+1≤H+B+1)) _)
  have oldPeak : a.peak≤32*(H+B+1):=oldP.trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨same,?_,?_,?_⟩
  · change s.stored+(widenSeen w input).result+1≤t.stored+B+1
    rw [wa];omega
  · change a.work+s.work+2*(a.stored+s.stored+1)+((widenSeen w input).gates+4*(w+input+2))≤
      f.work+t.work+32*(m+1)*(H+B+1)
    rw [show 32*(m+1)*(H+B+1)=32*m*(H+B+1)+32*(H+B+1) by ring]
    omega
  · change max a.peak (a.stored+s.peak+s.stored+((widenSeen w input).gates+4*(w+input+2)))≤32*(H+B+1)
    exact max_le oldPeak (by omega)

theorem WidthLedger.done {B m : ℕ} {a f : MeteredChild α} {s t : MeteredChild β}
    (old : WidthLedger B m a f) (last : LowerPrice s t) :
    let done:=followChild a s
    let bill:=followChild f t
    done.value=bill.value ∧ done.work≤bill.work+32*(m+1)*(bill.peak+B+1) ∧
      done.peak≤32*(bill.peak+B+1) := by
  intro done bill
  have top : priceVolume f≤bill.peak:=by dsimp [priceVolume,bill,followChild];omega
  have per : priceVolume f+B+1≤bill.peak+B+1:=by omega
  have time:=old.work.trans (Nat.add_le_add_left (Nat.mul_le_mul (by omega : 32*m≤32*(m+1)) per) _)
  have held:=old.stored
  have endPeak:=last.peak
  have oldPeak:=old.peak.trans (Nat.mul_le_mul_left _ per)
  constructor
  · exact last.value
  constructor
  · exact (Nat.add_le_add time last.work).trans_eq (by dsimp [bill,followChild];omega)
  · change max a.peak (a.stored+s.peak)≤32*(bill.peak+B+1)
    have both : f.stored+t.peak≤bill.peak:=le_max_right ..
    exact max_le oldPeak (by omega)

end MatchingPTAS.WeightBlocks
