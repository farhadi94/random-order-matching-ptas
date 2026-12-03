import MatchingPTAS.ResourceSerialPaidStage
import MatchingPTAS.ResourceSerialStoredScore
import MatchingPTAS.ResourceSerialGridWorkspace

namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap v q out : ℕ} {τ : ℚ}

/-- A serial cache-table implementation of the stored numerical callback.
Every table hit is a scan charged to the current tuple; the two endpoint
updates see exactly the same sign and magnitude words. -/
noncomputable def scannedScore (ids:n≤2^v) (a:ProgramRecipe O I W τ) (B u z w l:ℕ)
    (one:Word out) (ratio:Fin a.K→ℕ→Word q×Word q) (s:StoredFrame n a.K cap a.B out) (j:Fin a.K)
    (i:ℕ) (xs:List (Record n)) (v:Fin n) :=
  let f:=s.denote (val one);let g:=installedKernel a j i
  let cb:=answerCircuit ids W B u z (a.recipes j) inputUnits f.colors f.censors s.boxes xs v
  let labels:=uniqueEdges ids (xs.map Record.edge)
  let near:=rootRows ids labels.result v g.radius
  let val_:=cacheStage ids near.result g.support g.inner g.common l (rootPolynomial g) cb (fromNat w g.d)
  let field:=ratio j i
  let signed:=registerGrid out val_.result field.1 field.2 one
  WithGates.mk signed.result (labels.gates+near.gates+val_.gates+signed.gates)

theorem scanned_score (ids:n≤2^v) (a:ProgramRecipe O I W τ) (B u z w l H:ℕ)
    (menu:WidthMenu a n cap v B u z w l H) (one:Word out) (ratio:Fin a.K→ℕ→Word q×Word q)
    (s:StoredFrame n a.K cap a.B out) (j:Fin a.K) (i:ℕ) (xs:List (Record n)) (vtx:Fin n)
    (fit:xs.length≤cap) :
    let g:=installedKernel a j i;let D:=g.support
    let pay:=scannedScore ids a B u z w l one ratio s j i xs vtx
    let orig:=storedScore ids a B u z w l one ratio s j i xs vtx
    pay.result=orig.result ∧ pay.gates≤orig.gates+(D+1)*((cap+1)^D*lookupBudget D v):=by
  intro g D pay orig
  let f:=s.denote (val one)
  let cb:=answerCircuit ids W B u z (a.recipes j) inputUnits f.colors f.censors s.boxes xs vtx
  let labels:=uniqueEdges ids (xs.map Record.edge)
  let near:=rootRows ids labels.result vtx g.radius
  let rate:=fromNat w g.d
  have short : near.result.length≤cap:=by
    apply (root_rows ids labels.result vtx g.radius).2.2.trans
    rw [show labels.result=_ from (unique_edges ids (xs.map Record.edge)).1]
    exact (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using fit)
  obtain ⟨_,_,_,_,_,_,_,_,_,cw,lo,_,bounded,_⟩:=menu.ok j i
  have rank:(cap+1)^D<2^w:=(Nat.le_mul_of_pos_right _ (Nat.mul_pos (allowance_pos _ _) (Nat.pow_pos (show 0<g.d from lo)))).trans_lt bounded
  have room:(near.result.length+1)^D<2^w:= (Nat.pow_le_pow_left (Nat.add_le_add_right short 1) D).trans_lt rank
  let old:=stageWord near.result D g.inner g.common l (rootPolynomial g) cb rate
  let run:=cacheStage ids near.result D g.inner g.common l (rootPolynomial g) cb rate
  obtain ⟨eq,cost⟩:=cache_stage ids near.result D g.inner g.common l (rootPolynomial g) cb rate (short.trans_lt cw) room
  change run.result=old.result at eq;change run.gates≤old.gates+_ at cost
  let scale:=fun (y:Bool×Word (w+D+2))=>commonGrid out y (ratio j i).1 (ratio j i).2 one
  have upper:(D+1)*((near.result.length+1)^D*lookupBudget D v)≤(D+1)*((cap+1)^D*lookupBudget D v):=by gcongr
  have val_:(registerGrid out run.result (ratio j i).1 (ratio j i).2 one)=scale old.result:=by rw [register_grid,eq]
  constructor
  · change (registerGrid out run.result (ratio j i).1 (ratio j i).2 one).result=(scale old.result).result
    rw [val_]
  · change labels.gates+near.gates+run.gates+(registerGrid out run.result (ratio j i).1 (ratio j i).2 one).gates≤labels.gates+near.gates+old.gates+(scale old.result).gates+_
    rw [val_];omega

end MatchingPTAS.Resources.Serial
