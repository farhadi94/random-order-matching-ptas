import MatchingPTAS.ResourceKnownController
import MatchingPTAS.ResourceCodecs

/-! # A single fixed-width layout for the actual known-length copy

Every active mode is decoded from a fixed collection of array slots.
This proof includes the original records of both permanent rules and
temporary reference windows, including physical weight precision.
-/
namespace MatchingPTAS.Resources
open SamplingDriver
variable {n k cap b w B : ℕ}

def CompactSnap (n w : ℕ) := Vector (NarrowQ w) n × Vector (Fin (2^w)) n × Vector Bool n

def restoreSnap (s : CompactSnap n w) : State n :=
  ⟨s.1.map Subtype.val,s.2.1.map Fin.val,s.2.2⟩

def SnapBits (n w : ℕ) := (1+(w+w))*n+(w*n+1*n)
def snapCodec (n w : ℕ) : Codec (CompactSnap n w) (SnapBits n w) :=
  ((rationalCodec w).vec n).pair (((wordCodec w).vec n).pair (boolCodec.vec n))

def CompactWork (n cap B w : ℕ) :=
  Fin (2^3) × Box (SmallRecord n B) cap × CompactSnap n w × Finset (Fin n) ×
    Vector (NarrowQ w) n × Vector (NarrowQ w) n

def restoreWork (s : CompactWork n cap B w) : WorkSlot n cap :=
  let prior:=restoreSnap s.2.2.1
  let set:=s.2.2.2.1
  let x:=s.2.2.2.2.1.map Subtype.val
  let y:=s.2.2.2.2.2.map Subtype.val
  match s.1.val with
  | 0=>.reference prior (s.2.1.map Subtype.val)
  | 1=>.candidates prior set x y
  | 2=>.degrees prior set x y
  | 3=>.frozen prior
  | _=>.stopped

def BoxBits (v B cap : ℕ) := 1+(((v+v)+(B+B)+1)*cap)
def WorkBits (n v B cap w : ℕ) :=
  3+(BoxBits v B cap+(SnapBits n w+(n+((1+(w+w))*n+(1+(w+w))*n))))

def workCodec {n v : ℕ} (ids : n≤2^v) (B cap w : ℕ) : Codec (CompactWork n cap B w) (WorkBits n v B cap w) :=
  (wordCodec 3).pair ((boxCodec ids B cap).pair ((snapCodec n w).pair ((maskCodec n).pair
    (((rationalCodec w).vec n).pair ((rationalCodec w).vec n)))))

def CompactDeparture (n w : ℕ) := Fin (2^w) × Vector (Fin (2^w)) n
def restoreDeparture (p : CompactDeparture n w) : Departure n := ⟨p.1.val,p.2.map Fin.val⟩

def CompactFrame (n k cap b B w : ℕ) :=
  Vector (Finset (Fin n)) b × Vector (Finset (Fin n)) k × Vector (Box (SmallRecord n B) cap) k ×
  Vector (Option (CompactDeparture n w)) k × Vector (CompactWork n cap B w) k

def restoreFrame (s : CompactFrame n k cap b B w) : Frame n k cap b :=
  ⟨s.1,s.2.1,s.2.2.1.map (Box.map Subtype.val),s.2.2.2.1.map (Option.map restoreDeparture),
    s.2.2.2.2.map restoreWork⟩

def FrameBits (n v k cap b B w : ℕ) :=
  n*b+(n*k+(BoxBits v B cap*k+((w+w*n+1)*k + WorkBits n v B cap w*k)))

def frameCodec {n v : ℕ} (ids : n≤2^v) (k cap b B w : ℕ) :
    Codec (CompactFrame n k cap b B w) (FrameBits n v k cap b B w) :=
  ((maskCodec n).vec b).pair (((maskCodec n).vec k).pair (((boxCodec ids B cap).vec k).pair
    ((((wordCodec w).pair ((wordCodec w).vec n)).opt.vec k).pair ((workCodec ids B cap w).vec k))))

def Compactable (B w : ℕ) (s : Frame n k cap b) : Prop :=
  ∃x : CompactFrame n k cap b B w,restoreFrame x=s

/-- In a fixed public plan, there are a constant number k of tests and b
public color vectors. With cap≤A n Λ^C and w≤A Λ^Q, the entire physical
payload, including its abort flag, has the claimed semi-streaming size. -/
theorem frame_envelope (n v k cap b B w A C Q Λ : ℕ) (hn : 1≤n) (hΛ : 1≤Λ)
    (id : v≤Λ) (limit : cap≤A*n*Λ^C) (prec : w≤A*Λ^Q) :
    FrameBits n v k cap b B w+1 ≤
      (40*(k+b+1)*(A+1))*n*Λ^(C+Q)*(B+Λ) := by
  have pc : 1≤Λ^C := Nat.one_le_pow _ _ hΛ
  have pq : 1≤Λ^Q := Nat.one_le_pow _ _ hΛ
  let H:=n*(Λ^C*Λ^Q)*(B+Λ)
  have h1 : 1≤H := Nat.mul_pos (Nat.mul_pos hn (Nat.mul_pos pc pq)) (show 0<B+Λ by omega)
  have hN : n≤H := by
    dsimp [H];nlinarith [Nat.mul_le_mul pc pq,Nat.mul_le_mul_left n (Nat.mul_le_mul pc pq),
      Nat.mul_le_mul_left (n*(Λ^C*Λ^Q)) (by omega : 1≤B+Λ)]
  have row : n*w≤A*H := by
    dsimp [H]
    have h:=Nat.mul_le_mul_left n prec
    have lift:=Nat.mul_le_mul_left (n*(A*Λ^Q)) pc
    have amp:=Nat.mul_le_mul_left (n*(A*Λ^Q)*Λ^C) (show 1≤B+Λ by omega)
    nlinarith
  have ed : ((v+v)+(B+B)+1)*cap≤3*A*H := by
    have eo : ((v+v)+(B+B)+1)≤3*(B+Λ) := by omega
    have h:=Nat.mul_le_mul eo limit
    have lift:=Nat.mul_le_mul_left (3*(B+Λ)*(A*n*Λ^C)) pq
    dsimp [H];nlinarith
  have w1 : w≤n*w := by simpa using Nat.mul_le_mul_right w hn
  have box : BoxBits v B cap ≤ (1+3*A)*H := by unfold BoxBits;nlinarith
  have snap : SnapBits n w ≤ (2+3*A)*H := by unfold SnapBits;nlinarith
  have work : WorkBits n v B cap w ≤ (9+10*A)*H := by unfold WorkBits;nlinarith
  have frozen : w+w*n+1≤(1+2*A)*H := by nlinarith
  have C1:=Nat.mul_le_mul_right k box
  have C2:=Nat.mul_le_mul_right k work
  have C3:=Nat.mul_le_mul_right k frozen
  have C4:=Nat.mul_le_mul_right k hN
  have C5:=Nat.mul_le_mul_right b hN
  unfold FrameBits
  rw [pow_add]
  change _ ≤ (40*(k+b+1)*(A+1))*n*(Λ^C*Λ^Q)*(B+Λ)
  have eq : (40*(k+b+1)*(A+1))*n*(Λ^C*Λ^Q)*(B+Λ)=(40*(k+b+1)*(A+1))*H := by dsimp [H];ring
  rw [eq];nlinarith

end MatchingPTAS.Resources
