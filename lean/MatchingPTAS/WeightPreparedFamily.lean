import MatchingPTAS.WeightPreparedCut
import MatchingPTAS.WeightPublicSetup
import MatchingPTAS.WeightHorizonFamily
import MatchingPTAS.ResourceSerialCommonGrid

/-! Instantiate the small buffer, the public cutoff, and all length guesses
of a live weight block. Only samplers with a capped horizon are allocated. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Resources.Serial WeightBlocks UnknownLength

set_option maxHeartbeats 900000 in
theorem prepared_family {b : ℕ} {τ : ℚ} (hb : 20≤b) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃C E : ℕ,∀n h : ℕ,0<n →
    let Λ:=logBudget n h
    let T:=publicThreshold t I n (h+1) b (t.errorCount I)
    let f:=1+(1/(b:ℝ))/(b^b:ℕ)
    let j:=bankSize n f
    let cap:=2*n*(b^b*b*level b n h)
    let R:=(Λ+Λ)+(b^b+b^b)
    ∃w i v init setup : ℕ,j≤C*Λ ∧ w≤C*Λ ∧ i≤C*Λ ∧ v≤C*Λ ∧ init+setup≤C*Λ^E ∧
    ∀(Q short terminal tries S W P scratch : ℕ),
      let big:=fun N=>t.fairLabeled I n (h+1) Q N tries inputUnits
      (∀N,N≤n^2 → ∃r : ChildReader (big N),RoutedChild (b:=b) _ r.resident r.start r.step S W P) →
      let s:=S+(v+(2*n*T+1)*R)
      let cost:=W+(12*v+1+(2*(2*n*T)+2)*R)
      let peak:=P+(6*v+3+(4*(2*n*T)+3)*R)
      let A:=routedFairChild t hb I n h Q T short terminal tries
      ∃r : ChildReader A,RoutedChild (b:=b) A r.resident r.start r.step (bankStoredLimit j w i cap R s)
        (setup+bankWorkLimit j w cap R (16*v+cost) init)
        (max (scratch+setup) (bankPeakLimit j w i cap R s (max (12*v+3) peak) scratch)) := by
  have hb' : 1<b:=by omega
  let d:=b*b^b
  obtain ⟨D,U,e,gridWords⟩:=horizon_startup_words b hb'
  obtain ⟨V,cutoff⟩:=prepared_cut_bounds t I b (t.errorCount I)
  obtain ⟨Y,publicSetup⟩:=public_words b
  let F:=2*D+8
  let Z:=F+V
  let K:=U+V+Y+(D+4)*Z+2*d+8+F+D
  refine ⟨K,e+2,?_⟩
  intro n h hn Λ T f j cap R
  let l:=indexBits (n*n)
  let bound:=d*l
  let i:=bound+2
  let k:=d+2
  let z:=fromNat k d
  let w:=D*Λ+D+3*Λ+3
  let grid:=fun g : Fin j=>computeHorizon w z g.val
  let squareWord:=resizeWord l (startupWords b n h).result.1
  let size:=countBankRows (fromNat k (d+1)) z squareWord i bound
  let cut:=preparedCut t I n (h+1) b (t.errorCount I)
  let u:=cutWidth t I n (h+1) b (t.errorCount I)
  let v:=u+w
  let init:=size.gates+(∑g,(grid g).gates)+(i+w+j*w)
  let setup:=cut.gates+(j+3)*v+startupWordsFee b n h
  obtain ⟨_,countRoom,capRoom,jb,wb,right,work⟩:=gridWords n h hn
  have fitsL : n*n<2^l:=Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have inputReg : squareWord=fromNat l (n*n):=(startup_registers b n h l w fitsL capRoom).1
  obtain ⟨cutEq,cutBits,cutWork⟩:=cutoff n h
  have pos : 0<Λ:=Nat.succ_pos _
  have boundL : l≤2*Λ:=by
    change Nat.log 2 (n*n)+1≤_
    rw [←pow_two]
    exact (square_log n).trans (Nat.mul_le_mul_left _ (by dsimp [Λ,logBudget];omega))
  have index : i≤(2*d+2)*Λ:=by
    dsimp [i,bound]
    nlinarith only [Nat.mul_le_mul_left d boundL,pos]
  have width : v≤Z*Λ:=by
    change u≤V*Λ at cutBits
    change w≤F*Λ at wb
    dsimp only [v,Z];nlinarith only [cutBits,wb]
  have room : n*n<2^v:=countRoom.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left w u))
  change j≤D*Λ at jb
  obtain ⟨squareValue,capValue,startupBudget⟩:=publicSetup n h
  change val (startupWords b n h).result.1=n*n at squareValue
  change val (startupWords b n h).result.2=cap at capValue
  change startupWordsFee b n h≤Y*Λ^2 at startupBudget
  have setupBound : setup≤(V+(D+3)*Z+Y)*Λ^2:=by
    have rows : j+3≤(D+3)*Λ:=by nlinarith only [jb,pos]
    have scaled := Nat.mul_le_mul rows width
    dsimp only [setup]
    change cut.gates≤V*Λ^2 at cutWork
    nlinarith only [scaled,cutWork,startupBudget]
  have mainBound : init+setup≤K*Λ^(e+2):=by
    have one := Nat.pow_le_pow_right pos (show e≤e+2 by omega)
    have two := Nat.pow_le_pow_right pos (show 2≤e+2 by omega)
    have initBound : init≤U*Λ^e:=by
      dsimp only [init,size];rw [inputReg];exact work
    apply (Nat.add_le_add (initBound.trans (Nat.mul_le_mul_left U one))
      (setupBound.trans (Nat.mul_le_mul_left _ two))).trans
    rw [←Nat.add_mul]
    apply Nat.mul_le_mul_right
    dsimp [K,Z,F];nlinarith
  refine ⟨w,i,v,init,setup,jb.trans (Nat.mul_le_mul_right _ (by dsimp [K];omega)),
    wb.trans (Nat.mul_le_mul_right _ (by dsimp [K,F];omega)),
    index.trans (Nat.mul_le_mul_right _ (by dsimp [K];omega)),
    width.trans (Nat.mul_le_mul_right _ (by dsimp [K,Z];nlinarith)),mainBound,?_⟩
  intro Q short terminal tries S W P scratch big supplied s cost peak A
  let cutWord:=Resources.Serial.pad cut.result w
  have lim : val cutWord=2*n*T:=(pad_val ..).trans cutEq
  let top:=resizeWord v (startupWords b n h).result.1
  have topVal : val top=n*n:=(resize_word _ _ (squareValue.trans_lt room)).trans squareValue
  let guess (g : Fin j):=resizeWord v (grid g).result
  have same (g : Fin j) : val (guess g)=val (grid g).result:=
    resize_word _ _ ((val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left w u)))
  let small:=smallReader (n:=n) (2*n*T) short (b^b) R cutWord
  have shortBound:=small_reader_cost (b:=b) (2*n*T) short (b^b) Λ cutWord lim room
  let long (N : ℕ) (hN:N≤n*n) : ChildReader (big N):=(supplied N (by simpa [pow_two] using hN)).choose
  have up : 1<f:=by
    have bp : (0:ℝ)<b:=by exact_mod_cast (show 0<b by omega)
    dsimp [f];exact lt_add_of_pos_right _ (div_pos (by positivity) (by positivity))
  obtain ⟨reader,paid⟩:=family_reader T short terminal cap R scratch s cost peak f up size grid right countRoom capRoom
    cutWord lim top topVal guess same big long small
    (shortBound.enlarge _ small (Nat.le_add_left ..) (Nat.le_add_left ..) (Nat.le_add_left ..))
    (fun N hN=>(supplied N (by simpa [pow_two] using hN)).choose_spec.enlarge _ (long N hN)
      (Nat.le_add_right ..) (Nat.le_add_right ..) (Nat.le_add_right ..))
  exact ⟨paySetup reader setup (scratch+setup),setup_paid A reader _ _ _ setup (scratch+setup) paid⟩

end MatchingPTAS.CausalCall
