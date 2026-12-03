import MatchingPTAS.ResourceScratchPool
import MatchingPTAS.ResourceTotalSpace

/-! # Combined space envelope for sparse temporary representations
Two whole clock/frame snapshots allow copy-on-write. Sparse graph masks refer
to their physical row pool. Endpoint lists can explicitly store all n vertex
IDs. The quadratic arithmetic term concerns internal precision w only. The
cost of processing an input record of precision B is linear in B. -/
namespace MatchingPTAS.Resources

def scratchBits {n k cap b} (s : Frame n k cap b) (v B w q P e h a : ℕ) :=
  2*(((q+q+1)+(q+q+1)*P)+(FrameBits n v k cap b B w+1))+
  e*(pool s).length+h*(n*(v+1))+a*((w+1)^2+(B+w+1))

theorem transient_envelope {n k cap b} (s : Frame n k cap b) (v B w q P e h a A C Q H Λ : ℕ)
    (hn : 1≤n) (hΛ : 1≤Λ) (ids : v≤Λ) (limit : cap≤A*n*Λ^C) (prec : w≤A*Λ^Q)
    (plan : P≤H*Λ) (clock : q≤H*Λ) :
    scratchBits s v B w q P e h a ≤
      (2*(40*(k+b+1)*(A+1)+3*(H+1)^2)+2*k*e*A+2*h+a*((A+1)^2+(A+2)))*
        (n*Λ^(C+2*Q+2)*(B+Λ)) := by
  let Z:=n*Λ^(C+2*Q+2)*(B+Λ)
  have pw (z : ℕ) (hz : z≤C+2*Q+2) : Λ^z≤Λ^(C+2*Q+2):=Nat.pow_le_pow_right hΛ hz
  have big (z : ℕ) (hz : z≤C+2*Q+2) : n*Λ^z≤Z:=by
    dsimp [Z];calc
      _≤n*Λ^(C+2*Q+2):=Nat.mul_le_mul_left _ (pw _ hz)
      _≤_:=Nat.le_mul_of_pos_right _ (by omega)
  have lg (z : ℕ) (hz : z≤C+2*Q+2) : Λ^z≤Z:=by
    exact (Nat.le_mul_of_pos_left _ hn).trans (big _ hz)
  have large : 1≤Z:=by simpa using lg 0 (by omega)
  have raw : B≤Z:=by
    dsimp [Z]
    have vpos : 0<n*Λ^(C+2*Q+2):=Nat.mul_pos hn (Nat.pow_pos hΛ)
    exact (by omega : B≤B+Λ).trans (Nat.le_mul_of_pos_left _ vpos)
  have res:=total_space n v k cap b B w q P A C Q H Λ hn hΛ ids limit prec plan clock
  have old:(((q+q+1)+(q+q+1)*P)+(FrameBits n v k cap b B w+1))≤
      (40*(k+b+1)*(A+1)+3*(H+1)^2)*Z:=by
    apply res.trans
    have scaled:=Nat.mul_le_mul_left n (pw (C+Q+2) (by omega))
    have weights:=Nat.mul_le_mul_right (B+Λ) scaled
    have coef:=Nat.mul_le_mul_left (40*(k+b+1)*(A+1)+3*(H+1)^2) weights
    simpa [Z,Nat.mul_assoc] using coef
  have stored : cap≤A*Z:=limit.trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left A (big C (by omega)))
  have poolB : e*(pool s).length≤(2*k*e*A)*Z:=by
    calc
      _≤e*(2*k*cap):=Nat.mul_le_mul_left _ (pool_length s)
      _≤e*(2*k*(A*Z)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ stored)
      _=_:=by ring
  have vertex : n*(v+1)≤2*Z:=by
    have l:=big 1 (by omega)
    have b1 : n*Λ≤Z:=by simpa using l
    have vv : v+1≤2*Λ:=by omega
    calc
      _≤n*(2*Λ):=Nat.mul_le_mul_left _ vv
      _≤2*Z:=by nlinarith only [b1]
  have powPos:=Nat.one_le_pow Q Λ hΛ
  have short : w+1≤(A+1)*Λ^Q:=by nlinarith only [prec,powPos]
  have sq : (w+1)^2≤(A+1)^2*Z:=by
    calc
      _≤((A+1)*Λ^Q)^2:=Nat.pow_le_pow_left short _
      _=(A+1)^2*Λ^(2*Q):=by rw [mul_pow,show 2*Q=Q*2 by omega,pow_mul]
      _≤_:=Nat.mul_le_mul_left _ (lg _ (by omega))
  have wZ : w≤A*Z:=prec.trans (Nat.mul_le_mul_left _ (lg Q (by omega)))
  have temp : (w+1)^2+(B+w+1)≤((A+1)^2+(A+2))*Z:=by nlinarith only [sq,raw,wZ,large]
  have H1:=Nat.mul_le_mul_left 2 old
  have H2:=Nat.mul_le_mul_left h vertex
  have H3:=Nat.mul_le_mul_left a temp
  change _≤_*Z
  unfold scratchBits
  nlinarith only [H1,poolB,H2,H3]

end MatchingPTAS.Resources
