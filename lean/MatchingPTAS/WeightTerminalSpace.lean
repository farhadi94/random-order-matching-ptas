import MatchingPTAS.WeightRouterEOFTotal
import MatchingPTAS.WeightPublicScratch

/-! At end of stream the number of keys is logarithmic. The original
precision occurs linearly in the size of label tables and accumulators. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial ReportArrays
theorem public_terminal_space (b L : ℕ) (hb : 1<b) :
    ∃C : ℕ,∀n h B U m : ℕ,0<n→m≤n*U→
      let Λ:=logBudget n h
      jointBits b B n h Λ L m+64*(1+n*(B+2))+64≤C*n*(B+Λ)*Λ*(U+1) := by
  let k:=indexBits (b^b)
  let l:=indexBits (L^2*(b^b))
  let A:=100*(b+k+2)^4
  let D:=32*(b^b+b*b+2*b+3)+64
  let F:=1000*(2^(L^2)+1)*(L+1)^5
  let K:=(b+1)^2
  let H:=16*(b+1)^2
  let C:=(2*k+4)*K+12*A+D+32*H+16+2*F*(k+l+2)+320
  refine ⟨C,?_⟩
  intro n h B U m hn mcap Λ
  let z:=B+Λ
  have pos : 1≤Λ:=Nat.succ_pos _
  have bz : 1≤z:=by dsimp [z];omega
  have nz : n≤n*z:=by simpa using Nat.mul_le_mul_left n bz
  have base : 1≤n*z:=Nat.mul_pos hn bz
  have zL : z≤z*Λ:=by simpa using Nat.mul_le_mul_left z pos
  have nZ : 1≤n*z*Λ:=Nat.mul_pos base pos
  have lgn : Nat.log b n+1≤Λ:=by
    have small:=Nat.log_anti_left (n:=n) (by decide : 1<2) hb
    dsimp [Λ,logBudget];omega
  have count : b*(b+Nat.log b n+1)≤K*Λ:=by
    have bnd:=Nat.mul_le_mul_left b (show b≤b*Λ by simpa using Nat.mul_le_mul_left b pos)
    dsimp only [K];nlinarith only [bnd,Nat.mul_le_mul_left b lgn,pos]
  have wide : (Λ+Λ+(k+k)+1)*n+1≤(2*k+4)*n*z:=by
    have c:=Nat.mul_le_mul_right n (Nat.mul_le_mul_left (2*k+1) bz)
    have zw : Λ≤z:=by dsimp [z];omega
    nlinarith only [c,Nat.mul_le_mul_left n zw,base]
  have raw : rawBits n b Λ≤((2*k+4)*K)*n*z*Λ:=
    (Nat.mul_le_mul wide count).trans_eq (by ring)
  have xi : indexBits n≤Λ:=by dsimp [indexBits,Λ,logBudget];omega
  have mem : arithmeticWidth b B (indexBits n)≤H*(2*z):=
    (register_bound B b (indexBits n)).trans (Nat.mul_le_mul_left H (by dsimp [z];omega))
  have align : B+Λ+1≤2*z:=by dsimp [z];omega
  have logs : Nat.log b n+Λ+1≤2*Λ:=by omega
  have assembly : A*(n+1)*(B+Λ+1)*(Nat.log b n+Λ+1)≤(8*A)*n*z*Λ:=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left A (by omega : n+1≤2*n)) align) logs).trans_eq (by ring)
  have zscale : z≤n*z*Λ:=by
    apply (show z≤n*z by simpa using Nat.mul_le_mul_right z hn).trans
    simpa using Nat.mul_le_mul_left (n*z) pos
  have arithmetic:=Nat.mul_le_mul_left (32*H) zscale
  have ens : D*n*z≤D*n*z*Λ:=by simpa using Nat.mul_le_mul_left (D*n*z) pos
  have outer : outerBitsLimit b B n h Λ≤(12*A+D+32*H+16)*n*z*Λ:=by
    change A*(n+1)*(B+Λ+1)*(Nat.log b n+Λ+1)+D*n*z+16*arithmeticWidth b B (indexBits n)+16≤_
    nlinarith only [assembly,mem,arithmetic,ens,nZ,Nat.zero_le (A*n*z*Λ)]
  have rc : n+m+1≤2*n*(U+1):=by nlinarith only [mcap,hn,Nat.zero_le (n*U)]
  have g : k+Λ+l+1≤(k+l+2)*Λ:=by nlinarith only [Nat.mul_le_mul_left (k+l+1) pos]
  have search : childSearchBits n Λ (b^b) L m≤(2*F*(k+l+2))*n*Λ*(U+1):=
    (Nat.mul_le_mul (Nat.mul_le_mul_left F rc) g).trans_eq (by ring)
  have showBits : 64*(1+n*(B+2))+64≤320*n*z:=by
    have small : B+2≤3*z:=by dsimp [z];omega
    nlinarith only [Nat.mul_le_mul_left n small,base]
  have pad (c : ℕ) : c*n*z*Λ≤c*n*z*Λ*(U+1):=by
    simpa using Nat.mul_le_mul_left (c*n*z*Λ) (Nat.succ_pos U)
  have s2:=Nat.mul_le_mul_left (2*F*(k+l+2)) (Nat.mul_le_mul_right (U+1) (Nat.mul_le_mul_right Λ nz))
  have s3:=Nat.mul_le_mul_left 320 (show n*z≤n*z*Λ by simpa using Nat.mul_le_mul_left (n*z) pos)
  change _≤C*n*z*Λ*(U+1)
  dsimp only [jointBits,C]
  nlinarith only [raw,outer,search,showBits,s2,s3,pad ((2*k+4)*K),pad (12*A+D+32*H+16),pad 320]
end MatchingPTAS.WeightBlocks
