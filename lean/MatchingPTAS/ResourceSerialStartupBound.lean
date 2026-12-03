import MatchingPTAS.ResourceSerialROMBuild
import MatchingPTAS.ResourceSerialIncrement
import MatchingPTAS.ResourceSerialPolynomials
import MatchingPTAS.ResourceFairStageGrid

namespace MatchingPTAS.Resources.Serial

def voteLeafCost (S w : ℕ) := S*(3*(w*(10*(w+w)))+5*w)+
   (6*w+((2*w+1)*(6*w+w*(6*(w+1)))+2*(w*(6*(w+1)))))

def stageMakeCost (H M Λ w q : ℕ) :=
  2*((H*Λ+M)*(w*(10*(w+w))))+(w*(6*(w+1))+6*w+9*(w+1)+(w+2)*(6*(w+2)))+4*(q*(10*(q+q)))

def voteInitMajor (k s M H Λ : ℕ) :=
  let S:=H*Λ
  let w:=(s+s*(H+1)*M+2)*Λ
  let q:=(2*(s+s*(H+1)*M+1)+1)*Λ
  let wide:=(q+1)*(S+1)+1
  k*((S+1)*stageMakeCost H M Λ w q)+2*k*((8*(S+1)^3)*voteLeafCost S wide)

set_option maxRecDepth 38000 in
set_option maxHeartbeats 8000000 in
theorem vote_init_poly (k s M H : ℕ) : PolyCost (voteInitMajor k s M H):=by
  let ca:=s+s*(H+1)*M+2
  let cq:=2*(s+s*(H+1)*M+1)+1
  let wide:=fun x:ℕ=>(cq*x+1)*(H*x+1)+1
  have sc:PolyCost (fun x=>stageMakeCost H M x (ca*x) (cq*x)):=by
    simp only [stageMakeCost];polycost
  have ww:PolyCost wide:=by change PolyCost (fun x=>(cq*x+1)*(H*x+1)+1);polycost
  have vc:PolyCost (fun x=>voteLeafCost (H*x) (wide x)):=by
    simp only [voteLeafCost];polycost
  change PolyCost (fun x=>k*((H*x+1)*stageMakeCost H M x (ca*x) (cq*x))+
    2*k*((8*(H*x+1)^3)*voteLeafCost (H*x) (wide x)))
  polycost

def widenRatio {q} (w : ℕ) (s : Word q×Word q) :=(resizeWord w s.1,resizeWord w s.2)

theorem wider_ratio {q} (w:ℕ) (s:Word q×Word q) (h:q≤w) :
    ratioWord (widenRatio w s)=ratioWord s ∧
       val (widenRatio w s).1=val s.1 ∧ val (widenRatio w s).2=val s.2:=by
  have weak:2^q≤(2:ℕ)^w:=Nat.pow_le_pow_right (by decide) h
  simp [ratioWord,widenRatio,resize_word _ _ ((val_lt s.1).trans_le weak),resize_word _ _ ((val_lt s.2).trans_le weak)]

def buildRateBank {k} (gs:Fin k→Geometry) {s M} (H Λ:ℕ) (data:GeometryData gs s M) (j:Fin k) (o:ℕ)
    (field:Bool) :=
  let S:=H*Λ;let u:=wordBits (S+1);let q:=(2*(s+s*(H+1)*M+1)+1)*Λ
  let w:=(q+1)*(S+1)+1
  let inc:=fun i=>widenRatio w (computedIncrement gs H Λ data j i).result
  let leaf:=fun (key : Word ((u+u)+u))=>
    let a:=splitWord (u+u) u key;let b:=splitWord u u a.2
    let rate:=buildVote inc (gs j).stages (val a.1) (val b.1) (val b.2)
    WithGates.mk (resizeWord o (if field then rate.result.1 else rate.result.2)) rate.gates
  paidROM _ leaf

/-- Both entire physical rate lookup trees, including unused addresses,
are produced from a finite geometric stage table. The per-slot table
is reusable after the full bank of vote words has been generated. -/
theorem initialized_votes {k} (gs:Fin k→Geometry) {s M} (H Λ:ℕ) (data:GeometryData gs s M)
    (hs:∀j,(gs j).stages≤H*Λ) (pΛ:0<Λ) (o:ℕ) :
    let S:=H*Λ;let u:=wordBits (S+1);let q:=(2*(s+s*(H+1)*M+1)+1)*Λ
    let stageCost:=fun (j : Fin k) (i : ℕ)=>(computedIncrement gs H Λ data j i).gates
    (∀(j : Fin k) (field : Bool),(buildRateBank gs H Λ data j o field).result=rom3 (w:=u) (o:=o)
       (fun a b c=>let v:=voteRate (fun i=>(gs j).prefix (min i (gs j).stages)) a b c
                    if field then v.num.toNat else v.den)) ∧
    (∑j : Fin k,((∑i∈Finset.range ((gs j).stages+1),stageCost j i)+
       (buildRateBank gs H Λ data j o true).gates+(buildRateBank gs H Λ data j o false).gates))≤voteInitMajor k s M H Λ:=by
  intro S u q stageCost
  let w:=(q+1)*(S+1)+1
  let small:=(s+s*(H+1)*M+2)*Λ
  have inc (j) (i) := computed_increment gs H Λ data hs pΛ j i
  have wide : q≤w:=by dsimp [w];nlinarith only [Nat.zero_le (q*S)]
  have aux (j : Fin k) (field:Bool):=
    whole_vote_rom (gs j) u o q (fun i=>widenRatio w (computedIncrement gs H Λ data j i).result)
      (by dsimp [w];gcongr;exact hs j) (fun i=>by
        obtain ⟨rv,a,b⟩:=wider_ratio w (computedIncrement gs H Λ data j i).result wide
        rw [rv,a,b]
        exact ⟨(inc j i).1,(val_lt _).le,(inc j i).2.1,(val_lt _).le⟩) field
  refine ⟨fun j field=>(aux j field).1,?_⟩
  let U:=stageMakeCost H M Λ small q
  let V:=(8*(S+1)^3)*voteLeafCost S w
  have root (j) (field) : (buildRateBank gs H Λ data j o field).gates≤V:=by
    apply (aux j field).2.trans
    apply Nat.mul_le_mul (rate_table_size _)
    change voteLeafCost _ _≤voteLeafCost S w
    unfold voteLeafCost;gcongr;exact hs j
  have row (j) : (∑i∈Finset.range ((gs j).stages+1),stageCost j i)≤(S+1)*U:=by
    apply (Finset.sum_le_sum (s:=Finset.range ((gs j).stages+1)) (g:=fun _=>U) (fun i _=>(inc j i).2.2)).trans
    simpa using Nat.mul_le_mul_right U (Nat.add_le_add_right (hs j) 1)
  apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _=>(S+1)*U+V+V)
    (fun j _=>Nat.add_le_add (Nat.add_le_add (row j) (root j true)) (root j false))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change k*((S+1)*U+V+V)=k*((S+1)*U)+2*k*V
  ring

end MatchingPTAS.Resources.Serial
