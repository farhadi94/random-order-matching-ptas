import MatchingPTAS.ResourceSerialPhysicalStage
import MatchingPTAS.ResourceSerialAddressedScore

namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap v q out : ℕ} {τ:ℚ}

noncomputable def physicalScore (ids:n≤2^v) (a:ProgramRecipe O I W τ) (B u z w l:ℕ)
    (one:Word out) (ratio:Fin a.K→ℕ→Word q×Word q) (s:StoredFrame n a.K cap a.B out)
    (j:Fin a.K) (i:ℕ) (xs:List (Record n)) (x:Fin n) :=
  let S:=scoreHeight a j
  let num:=readPublic S i (fun i=>(ratio j i).1)
  let den:=readPublic S i (fun i=>(ratio j i).2)
  let rate:=readPublic S i (fun i=>fromNat w (installedKernel a j i).d)
  let f:=s.denote (val one);let g:=installedKernel a j i
  let callback:=answerCircuit ids W B u z (a.recipes j) inputUnits f.colors f.censors s.boxes xs x
  let labels:=uniqueEdges ids (xs.map Record.edge);let near:=rootRows ids labels.result x g.radius
  let tally:=physicalStage ids near.result g.support g.inner g.common l (rootPolynomial g) callback rate.result
  let signed:=registerGrid out tally.result num.result den.result one
  WithGates.mk signed.result ((labels.gates+near.gates+tally.gates+signed.gates)+(num.gates+den.gates+rate.gates))

theorem physical_score_words (ids:n≤2^v) (a:ProgramRecipe O I W τ) (B u z w l H:ℕ)
    (menu:WidthMenu a n cap v B u z w l H) (one:Word out) (ratio:Fin a.K→ℕ→Word q×Word q)
    (s:StoredFrame n a.K cap a.B out) (j:Fin a.K) (i:ℕ) (xs:List (Record n)) (x:Fin n)
    (fit:xs.length≤cap) :
    let g:=installedKernel a j i;let D:=g.support
    let full:=physicalScore ids a B u z w l one ratio s j i xs x
    let old:=addressedScore ids a B u z w l one ratio s j i xs x
    full.result=old.result ∧ full.gates≤old.gates+(D+1)*((cap+1)^D*templatePositionCost D v l):=by
  intro g D full old
  let f:=s.denote (val one)
  let cb:=answerCircuit ids W B u z (a.recipes j) inputUnits f.colors f.censors s.boxes xs x
  let labels:=uniqueEdges ids (xs.map Record.edge)
  let near:=rootRows ids labels.result x g.radius
  have short:near.result.length≤cap:=by
    apply (root_rows ids labels.result x g.radius).2.2.trans
    rw [show labels.result=_ from (unique_edges ids (xs.map Record.edge)).1]
    exact (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using fit)
  obtain ⟨_,_,_,_,_,_,_,_,_,cw,lo,_,bounded,_⟩:=menu.ok j i
  have rank:(cap+1)^D<2^w:=(Nat.le_mul_of_pos_right _ (Nat.mul_pos (allowance_pos _ _) (Nat.pow_pos (show 0<g.d from lo)))).trans_lt bounded
  have room:(near.result.length+1)^D<2^w:=(Nat.pow_le_pow_left (Nat.add_le_add_right short 1) D).trans_lt rank
  let rate:=(readPublic (scoreHeight a j) i (fun i=>fromNat w (installedKernel a j i).d)).result
  let a0:=cacheStage ids near.result D g.inner g.common l (rootPolynomial g) cb rate
  let a1:=physicalStage ids near.result D g.inner g.common l (rootPolynomial g) cb rate
  obtain ⟨eq,fee⟩:=physical_stage ids near.result D g.inner g.common l (rootPolynomial g) cb rate (short.trans_lt cw) room
  change a1.result=a0.result at eq
  change a1.gates≤a0.gates+_ at fee
  have add:(D+1)*((near.result.length+1)^D*templatePositionCost D v l)≤(D+1)*((cap+1)^D*templatePositionCost D v l):=by gcongr
  let cost:=fun (x:Bool×Word (w+D+2))=>registerGrid out x
    (readPublic (scoreHeight a j) i (fun k=>(ratio j k).1)).result
    (readPublic (scoreHeight a j) i (fun k=>(ratio j k).2)).result one
  constructor
  · change (cost a1.result).result=(cost a0.result).result;rw [eq]
  · change (labels.gates+near.gates+a1.gates+(cost a1.result).gates)+_≤(labels.gates+near.gates+a0.gates+(cost a0.result).gates)+_+_
    rw [eq];omega
end MatchingPTAS.Resources.Serial
