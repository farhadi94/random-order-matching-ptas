import MatchingPTAS.ResourceSerialLoopRegister
import MatchingPTAS.ResourceFairStageGrid

namespace MatchingPTAS.Resources.Serial

def romCodec (o : ℕ) : (a : ℕ)→Codec (ROM o a) (o*2^a)
  | 0=>by
    simp only [pow_zero,Nat.mul_one]
    exact ⟨(fun | .leaf x=>(stackWord o).put x),by
      intro x y h;cases x with | leaf a=>cases y with | leaf b=>exact congrArg ROM.leaf ((stackWord o).inj h)⟩
  | a+1=>by
    let old:=romCodec o a
    have d:o*2^a+o*2^a=o*2^(a+1):=by rw [pow_succ];ring
    let enc (r : ROM o (a+1)) : Fin (2^(o*2^a+o*2^a)):=match r with | .fork x y=>pack₂ (old.put x) (old.put y)
    refine ⟨fun r=>finCongr (congrArg (2^·) d) (enc r),?_⟩
    intro r t h
    have eq:enc r=enc t:=(finCongr _).injective h
    cases r with | fork lo hi=>cases t with | fork left right=>
      obtain ⟨f,g⟩:=pack₂_inj eq
      exact congrArg₂ ROM.fork (old.inj f) (old.inj g)

/-- One bank table for each of both numerator/denominator fields of
every frozen slot. The full lookup tree fits the stated budget,
including all addresses that never occur in a legal trajectory. -/
theorem vote_rom_space (k D A Λ : ℕ) (p:0<Λ) (S w : ℕ) (stage:S≤D*Λ) (width:w≤A*Λ^2) :
    let u:=wordBits (S+1)
    let mem:=2*k*((w+1)*2^((u+u)+u))
    Nonempty (Codec (Vector (ROM (w+1) ((u+u)+u)) (2*k)) (((w+1)*2^((u+u)+u))*(2*k))) ∧
      mem≤16*k*(A+1)*(D+1)^3*Λ^5 := by
  intro u mem
  refine ⟨⟨(romCodec (w+1) ((u+u)+u)).vec (2*k)⟩,?_⟩
  have iw:=rate_table_size S
  have shape:S+1≤(D+1)*Λ:=by nlinarith
  have sz:2^((u+u)+u)≤8*(((D+1)*Λ)^3):=iw.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left shape _))
  have pp:1≤Λ^2:=Nat.one_le_pow _ _ p
  have bits:w+1≤(A+1)*Λ^2:=by nlinarith
  change 2*k*((w+1)*2^((u+u)+u))≤_
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul bits sz)).trans_eq (by ring)

end MatchingPTAS.Resources.Serial
