import MatchingPTAS.ResourceSerialCacheScore
import MatchingPTAS.ResourceSerialConfiguredScale
import MatchingPTAS.ResourceSerialROM

namespace MatchingPTAS.Resources.Serial
open CausalCall

/-- Multiplex one bank of its stage-indexed public words. Every padded
leaf is wired to the final already stored word. On a physical command
the index is at most the terminal stage. -/
def readPublic {w} (S i:ℕ) (table:ℕ→Word w) :=
  let u:=wordBits (S+1)
  readROM (makeROM u (fun x=>table (min (val x) S))) (fromNat u (min i S))

theorem read_public {w} (S i:ℕ) (table:ℕ→Word w) :
    (readPublic S i table).result=table (min i S) ∧
      (readPublic S i table).gates≤8*(S+1)*w:=by
  let u:=wordBits (S+1)
  have bounds:=wordBounds (S+1) (by omega)
  have fit:min i S<2^u:=(Nat.lt_succ_of_le (min_le_right ..)).trans_le bounds.1
  obtain ⟨eq,cost⟩:=rom_exact (fun x:Word u=>table (min (val x) S)) (fromNat u (min i S))
  refine ⟨?_,?_⟩
  · simpa only [readPublic,u,fromNat_val _ _ fit,min_assoc,min_self] using eq
  · change (readPublic S i table).gates+4*w=2^u*(4*w) at cost
    exact (Nat.le_add_right _ _).trans <| cost.trans_le <| (Nat.mul_le_mul_right (4*w) bounds.2).trans_eq (by ring)

def publicReadBill (S q w:ℕ) :=8*(S+1)*(q+q+w)

noncomputable def scoreHeight {O I W} {τ:ℚ} (a:ProgramRecipe O I W τ) (j:Fin a.K) :=
  (a.spec (startSlot (priceSlots W τ) j)).stages

theorem inverse_clamp (g:Geometry) (i:ℕ) : g.inverseRate (min i g.stages)=g.inverseRate i:=by
  simp only [Geometry.inverseRate,Geometry.degree,show g.stages-min i g.stages=g.stages-i by omega]

theorem scale_clamp {O I W} {τ:ℚ} (a:ProgramRecipe O I W τ) {s M}
    (d:GeometryData a.spec s M) (q:ℕ) (j:Fin a.K) (i:ℕ) :
    configuredScale a d q j (min i (scoreHeight a j))=configuredScale a d q j i:=by
  let slot:=startSlot (priceSlots W τ) j;let g:=a.spec slot
  have sub:g.stages-min i g.stages=g.stages-i:=by omega
  simp only [configuredScale,stageScale,scoreHeight,slot,g] at sub ⊢
  simp only [sub,inverse_clamp,installedKernel]

variable {O I W n cap v q out : ℕ} {τ:ℚ}

noncomputable def addressedScore (ids:n≤2^v) (a:ProgramRecipe O I W τ) (B u z w l:ℕ)
    (one:Word out) (ratio:Fin a.K→ℕ→Word q×Word q) (s:StoredFrame n a.K cap a.B out)
    (j:Fin a.K) (i:ℕ) (xs:List (Record n)) (x:Fin n) :=
  let S:=scoreHeight a j
  let num:=readPublic S i (fun i=>(ratio j i).1)
  let den:=readPublic S i (fun i=>(ratio j i).2)
  let rate:=readPublic S i (fun i=>fromNat w (installedKernel a j i).d)
  let f:=s.denote (val one);let g:=installedKernel a j i
  let callback:=answerCircuit ids W B u z (a.recipes j) inputUnits f.colors f.censors s.boxes xs x
  let labels:=uniqueEdges ids (xs.map Record.edge);let near:=rootRows ids labels.result x g.radius
  let tally:=cacheStage ids near.result g.support g.inner g.common l (rootPolynomial g) callback rate.result
  let signed:=registerGrid out tally.result num.result den.result one
  WithGates.mk signed.result ((labels.gates+near.gates+tally.gates+signed.gates)+(num.gates+den.gates+rate.gates))

theorem addressed_score (ids:n≤2^v) (a:ProgramRecipe O I W τ) (B u z w l:ℕ)
    (one:Word out) (ratio:Fin a.K→ℕ→Word q×Word q)
    (clamped:∀j i,ratio j (min i (scoreHeight a j))=ratio j i)
    (s:StoredFrame n a.K cap a.B out) (j:Fin a.K) (i:ℕ) (xs:List (Record n)) (x:Fin n) :
    let run:=addressedScore ids a B u z w l one ratio s j i xs x
    let old:=scannedScore ids a B u z w l one ratio s j i xs x
    run.result=old.result ∧ run.gates≤old.gates+publicReadBill (scoreHeight a j) q w:=by
  intro run old;let S:=scoreHeight a j
  let num:=readPublic S i (fun i=>(ratio j i).1);let den:=readPublic S i (fun i=>(ratio j i).2)
  let rate:=readPublic S i (fun i=>fromNat w (installedKernel a j i).d)
  obtain ⟨un,cn⟩:=read_public S i (fun i=>(ratio j i).1)
  obtain ⟨ud,cd⟩:=read_public S i (fun i=>(ratio j i).2)
  obtain ⟨ur,cr⟩:=read_public S i (fun i=>fromNat w (installedKernel a j i).d)
  have nr:num.result=(ratio j i).1:=un.trans (congrArg Prod.fst (clamped j i))
  have dr:den.result=(ratio j i).2:=ud.trans (congrArg Prod.snd (clamped j i))
  have rt:rate.result=fromNat w (installedKernel a j i).d:=
    ur.trans <| congrArg (fromNat w) (inverse_clamp (a.spec (startSlot (priceSlots W τ) j)) i)
  have fee:num.gates+den.gates+rate.gates≤publicReadBill S q w:=
    (Nat.add_le_add (Nat.add_le_add cn cd) cr).trans_eq (by unfold publicReadBill;ring)
  change (addressedScore ..).result=(scannedScore ..).result ∧ _
  dsimp only [run,old,addressedScore,scannedScore]
  dsimp only [num,den,rate,S] at nr dr rt fee
  rw [nr,dr,rt]
  exact ⟨rfl,Nat.add_le_add_left fee _⟩

theorem public_read_room (T c Y:ℕ) : ∃P:Polynomial ℕ,∀n Λ S,
    0<n→S≤T*Λ→publicReadBill S (c*Λ) (Y*(Λ+1))≤n*P.eval Λ:=by
  let X:=Polynomial.X (R:=ℕ);let K:ℕ→Polynomial ℕ:=Polynomial.C
  let P:=8*(K T*X+1)*(K c*X+K c*X+K Y*(X+1))
  refine ⟨P,?_⟩;intro n Λ S hn stage
  apply le_trans _ (Nat.le_mul_of_pos_left (P.eval Λ) hn)
  simp only [P,K,X,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  unfold publicReadBill;gcongr

end MatchingPTAS.Resources.Serial
