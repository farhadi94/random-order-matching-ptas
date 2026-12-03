import MatchingPTAS.WeightPreparedFamily
import MatchingPTAS.WeightPublicBankSpace
import MatchingPTAS.ResourceSerialNumericEnvelope

namespace MatchingPTAS.CausalCall
open Resources Resources.Serial UnknownLength WeightBlocks

private def familyStorage (u : ℕ) := 64*(16*(u+1)^2+1)^2

private theorem prepared_space_limit (n j w i v cap R S P T init setup u : ℕ) (hn : 0<n)
    (jB : j≤u) (wB : w≤u) (iB : i≤u) (vB : v≤u) (rB : R≤u) (tB : T≤u)
    (cB : cap≤n*u) (sB : S≤n*u) (pB : P≤n*u) (aB : init+setup≤u) :
    let s:=S+(v+(2*n*T+1)*R)
    let peak:=P+(6*v+3+(4*(2*n*T)+3)*R)
    bankStoredLimit j w i cap R s≤n*familyStorage u ∧
      max ((init+setup)+setup) (bankPeakLimit j w i cap R s (max (12*v+3) peak) (init+setup))≤n*familyStorage u:=by
  intro s peak
  let k:=16*(u+1)^2
  have one : 1≤n:=hn
  have uK : u≤k:=by dsimp [k];nlinarith only [Nat.zero_le (u*u)]
  have un : u≤n*u:=Nat.le_mul_of_pos_left _ hn
  have s1 : s≤n*u+(u+(2*n*u+1)*u):=by dsimp only [s];gcongr
  have s2 : peak≤n*u+(6*u+3+(4*(2*n*u)+3)*u):=by dsimp only [peak];gcongr
  have B1 : n*u+(u+(2*n*u+1)*u)≤n*k:=by
    obtain ⟨a,ha⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [ha];dsimp[k];ring_nf;omega
  have B2 : n*u+(6*u+3+(4*(2*n*u)+3)*u)≤n*k:=by
    obtain ⟨a,ha⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [ha];dsimp[k];ring_nf;omega
  have small : 12*v+3≤n*k:=by
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 vB) 3)
    apply le_trans _ (Nat.le_mul_of_pos_left k hn)
    dsimp[k];nlinarith only [Nat.zero_le (u*u)]
  have nu:=Nat.mul_le_mul_left n uK
  obtain ⟨a,b⟩:=bank_public_space n k hn j w i cap R s (max (12*v+3) peak) (init+setup)
    (jB.trans uK) (wB.trans uK) (iB.trans uK) (rB.trans uK) (cB.trans nu) (s1.trans B1)
    (max_le small (s2.trans B2)) (aB.trans (un.trans nu))
  have f : 32*(k+1)^2≤familyStorage u:=by change 32*(k+1)^2≤64*(k+1)^2;gcongr;decide
  have f1 : 16*(k+1)^2≤32*(k+1)^2:=by gcongr;decide
  have startup : init+setup+setup≤n*familyStorage u:=by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hn)
    change _≤64*(k+1)^2
    have su : setup≤u:=by omega
    have u1 : init+setup+setup≤k+k:=by omega
    exact u1.trans (by nlinarith only [Nat.zero_le (k*k)])
  exact ⟨a.trans (Nat.mul_le_mul_left _ (f1.trans f)),max_le startup (b.trans (Nat.mul_le_mul_left _ f))⟩

private def familyGates (x : ℕ) :=
  let W:=16*x+(x+(12*x+1+(2*(2*x*x)+2)*x))
  x+(x+x*W)+(5*x+(x+1)*(6*x+1)+(2*x+1)*x+x*W)

private theorem prepared_gate_limit (n j w v cap R W T init setup x : ℕ)
    (nB : n≤x) (jB : j≤x) (wB : w≤x) (vB : v≤x) (cB : cap≤x) (rB : R≤x)
    (wG : W≤x) (tB : T≤x) (aB : init+setup≤x) :
    let cost:=W+(12*v+1+(2*(2*n*T)+2)*R)
    setup+bankWorkLimit j w cap R (16*v+cost) init≤familyGates x:=by
  intro cost
  have initB : init≤x:=by omega
  have setB : setup≤x:=by omega
  let q:=16*x+(x+(12*x+1+(2*(2*x*x)+2)*x))
  have qB : 16*v+cost≤q:=by dsimp [q,cost];gcongr
  unfold bankWorkLimit
  rw [←Nat.add_max_add_left]
  apply max_le
  · apply le_trans _ (show x+(x+x*q)≤familyGates x from Nat.le_add_right ..)
    gcongr
  · apply le_trans _ (show x+(5*x+(x+1)*(6*x+1)+(2*x+1)*x+x*q)≤familyGates x by
      dsimp only [familyGates,q];omega)
    gcongr

private theorem evalCost (p : Polynomial ℕ) : PolyCost (fun x=>p.eval x):=⟨p,fun _=>le_rfl⟩


/-- The installed bounded-weight readers for all horizon guesses form
one reader with polynomial work per input record and near-linear space.
The public initializer is charged once to the maximum live workspace. -/
theorem prepared_family_budget {b : ℕ} {τ : ℚ} (hb : 20≤b) (t : TuningInput (b^b) τ) (I : ℕ)
    (held fee : Polynomial ℕ) :
    ∃storage time : Polynomial ℕ,∀n h,0<n →
    ∀Q short terminal tries,
    let Λ:=logBudget n h
    let x:=n+Λ+1
    let T:=publicThreshold t I n (h+1) b (t.errorCount I)
    let big:=fun N=>t.fairLabeled I n (h+1) Q N tries inputUnits
    (∀N,N≤n^2 → ∃r : ChildReader (big N),RoutedChild (b:=b) _ r.resident r.start r.step
      (n*held.eval Λ) (fee.eval x) (n*held.eval Λ)) →
    let A:=routedFairChild t hb I n h Q T short terminal tries
    ∃r : ChildReader A,RoutedChild (b:=b) A r.resident r.start r.step (n*storage.eval Λ)
      (time.eval x) (n*storage.eval Λ):=by
  obtain ⟨C,E,prepared⟩:=prepared_family hb t I
  obtain ⟨D,caps⟩:=public_parameters b (by omega)
  obtain ⟨A,small⟩:=threshold_size t I b (t.errorCount I)
  let d:=(t.rankGate I).exponent
  let X:=Polynomial.X (R:=ℕ)
  let base:Polynomial ℕ:=Polynomial.C C*X+Polynomial.C C*X^E+Polynomial.C A*(2*X)^d+
      Polynomial.C D*X+(X+X+Polynomial.C (b^b+b^b))+held+1
  let storage:Polynomial ℕ:=64*(16*(base+1)^2+1)^2
  let arg:Polynomial ℕ:=X*(base+1)+fee
  have xp:=evalCost arg
  obtain ⟨time,enough⟩ : PolyCost (fun y=>familyGates (arg.eval y)):=by
    dsimp only [familyGates];polycost
  refine ⟨storage,time,?_⟩
  intro n h hn Q short terminal tries Λ x T big supply bank
  let j:=bankSize n (1+(1/(b:ℝ))/(b^b:ℕ))
  let cap:=2*n*(b^b*b*level b n h)
  let R:=(Λ+Λ)+(b^b+b^b)
  obtain ⟨w,i,v,init,setup,jb,wb,ib,vb,assembly,mk⟩:=prepared n h hn
  have prep:=mk Q short terminal tries (n*held.eval Λ) (fee.eval x) (n*held.eval Λ) (init+setup) supply
  obtain ⟨r,paid⟩:=prep
  let u:=base.eval Λ
  have hu:u=C*Λ+C*Λ^E+A*(2*Λ)^d+D*Λ+(Λ+Λ+(b^b+b^b))+held.eval Λ+1:=by simp [u,base,X]
  have next : logBudget n (h+1)≤2*Λ:=by dsimp [Λ,logBudget];omega
  have t0 : T≤A*(2*Λ)^d:=(small n (h+1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left next _))
  have tB : T≤u:=by omega
  have param : C*Λ≤u:=by omega
  change init+setup≤C*Λ^E at assembly
  have initB : init+setup≤u:=by omega
  have rB : R≤u:=by dsimp only [R];omega
  have one : 0<Λ:=Nat.succ_pos _
  have cap0 : cap≤n*(D*Λ):=by simpa [cap,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using (caps n h hn).2.2.2.2.2
  have capB : cap≤n*u:=cap0.trans (Nat.mul_le_mul_left _ (by omega))
  have sB : n*held.eval Λ≤n*u:=Nat.mul_le_mul_left _ (by omega)
  have sLimit:=prepared_space_limit n j w i v cap R (n*held.eval Λ) (n*held.eval Λ) T init setup u hn
    (jb.trans param) (wb.trans param) (ib.trans param) (vb.trans param) rB tB capB sB sB initB
  have mem:n*familyStorage u=n*storage.eval Λ:=by simp [storage,familyStorage,u]
  have nx : n≤x:=by dsimp [x];omega
  have lx : Λ≤x:=by dsimp [x];omega
  have x1 : 0<x:=by dsimp [x];omega
  have grow : u≤base.eval x:=polys_mono base lx
  have xa : x≤arg.eval x:=by
    simp only [arg,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one]
    exact (Nat.le_mul_of_pos_right x (Nat.succ_pos _)).trans (Nat.le_add_right ..)
  have ua : u≤arg.eval x:=by
    apply grow.trans
    simp only [arg,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one]
    exact ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ x1)).trans (Nat.le_add_right ..)
  have ca : cap≤arg.eval x:=by
    apply capB.trans
    simp only [arg,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one]
    exact (Nat.mul_le_mul nx (grow.trans (Nat.le_succ _))).trans (Nat.le_add_right ..)
  have feeB : fee.eval x≤arg.eval x:=by simp only [arg,Polynomial.eval_add];exact Nat.le_add_left ..
  have work:=prepared_gate_limit n j w v cap R (fee.eval x) T init setup (arg.eval x)
    (nx.trans xa) ((jb.trans param).trans ua) ((wb.trans param).trans ua) ((vb.trans param).trans ua) ca
    (rB.trans ua) feeB (tB.trans ua) (initB.trans ua)
  exact ⟨r,paid.enlarge bank r (sLimit.1.trans_eq mem) (work.trans (enough x)) (sLimit.2.trans_eq mem)⟩

end MatchingPTAS.CausalCall
