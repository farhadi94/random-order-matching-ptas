import MatchingPTAS.WeightMeteredHorizonBank
import MatchingPTAS.WeightRouterArrivalPeak
import MatchingPTAS.WeightPublicScratch

/-! The two outer families of simultaneous copies preserve linear
dependence on the number of vertices. All factors involving the public
parameter are polynomial in its logarithmic size. -/
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources

theorem bank_public_space (n U : ℕ) (positive : 0<n)
    (j w t cap R S P scratch : ℕ) (rows : j≤U) (width : w≤U) (index : t≤U) (digits : R≤U)
    (data : cap≤n*U) (stored : S≤n*U) (peak : P≤n*U) (init : scratch≤n*U) :
    bankStoredLimit j w t cap R S≤n*(16*(U+1)^2) ∧
      bankPeakLimit j w t cap R S P scratch≤n*(32*(U+1)^2) := by
  have mem : bankStoredLimit j w t cap R S≤bankStoredLimit U U U (n*U) U (n*U):=by
    unfold bankStoredLimit bankHeader;gcongr
  have tmp : bankPeakLimit j w t cap R S P scratch≤bankPeakLimit U U U (n*U) U (n*U) (n*U) (n*U):=by
    unfold bankPeakLimit bankStoredLimit bankHeader;apply max_le_max
    · apply Nat.add_le_add <;> first | apply max_le_max | skip
      all_goals gcongr
    · gcongr
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero positive.ne'
  refine ⟨mem.trans ?_,tmp.trans ?_⟩
  · unfold bankStoredLimit bankHeader;simp only [Nat.succ_eq_add_one];ring_nf;omega
  · unfold bankPeakLimit bankStoredLimit bankHeader
    apply max_le
    · rw [←Nat.add_max_add_left]
      apply max_le <;> simp only [Nat.succ_eq_add_one] <;> ring_nf <;> omega
    · simp only [Nat.succ_eq_add_one];ring_nf;omega

theorem outer_public_space {b : ℕ} (hb : 1<b) (n h B U S P : ℕ) (positive : 0<n)
    (stored : S≤n*U) (peak : P≤n*U) :
    let Λ:=logBudget n h
    let T:=b*(b+Nat.log b n+1)
    let C:=512*(b+1)^3+4*(b+1)*(b^b+1)
    (T*S+routeStorage b B n)+(2*T*(S+1)+S+P+routeStorageLimit b B n)≤
      (8*(b+1)^2+4*C+2)*n*(B+Λ)*Λ*(U+1) := by
  intro Λ T C
  have pos : 0<Λ:=Nat.succ_pos _
  have less : Nat.log b n≤Nat.log 2 n:=Nat.log_anti_left (by decide) (by omega)
  have idx : indexBits n≤Λ:=by dsimp [indexBits,Λ,logBudget];omega
  have l : Nat.log b n+1≤Λ:=by dsimp [Λ,logBudget];omega
  have t : T≤(b+1)^2*Λ:=by
    have bw:=Nat.mul_le_mul_left b (show b≤b*Λ by simpa using Nat.mul_le_mul_left b pos)
    dsimp only [T];nlinarith only [bw,Nat.mul_le_mul_left b l,pos]
  let Z:=B+Λ
  have z : 0<Z:=by dsimp [Z];omega
  have a:=router_public_scratch hb B n h
  have scratch : routeStorage b B n≤2*C*Λ*Z:=a
  have env : routeStorageLimit b B n≤2*C*Λ*Z:=by
    change C*(B+1)*(indexBits n+Nat.log b n+1)≤2*C*Λ*Z
    have lhs:=Nat.mul_le_mul (Nat.mul_le_mul_left C (show B+1≤Z by dsimp [Z];omega)) (show indexBits n+Nat.log b n+1≤2*Λ by omega)
    exact lhs.trans_eq (by ring)
  let K:=(b+1)^2
  have mono : (T*S+routeStorage b B n)+(2*T*(S+1)+S+P+routeStorageLimit b B n)≤
      ((K*Λ)*(n*U)+2*C*Λ*Z)+(2*(K*Λ)*(n*U+1)+n*U+n*U+2*C*Λ*Z):=by gcongr
  apply mono.trans
  change _≤(8*K+4*C+2)*n*Z*Λ*(U+1)
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero positive.ne'
  obtain ⟨v,hv⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨q,hq⟩:=Nat.exists_eq_succ_of_ne_zero z.ne'
  rw [hm,hv,hq]
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

end MatchingPTAS.WeightBlocks
