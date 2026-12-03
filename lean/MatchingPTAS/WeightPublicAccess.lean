import MatchingPTAS.ResourceSerialChildMenu
import MatchingPTAS.ResourceSerialReachedCondition
import MatchingPTAS.ResourceSerialNumericEnvelope
import MatchingPTAS.ResourceSerialPolynomials

namespace MatchingPTAS.Resources.Serial
open CausalCall UnknownLength WeightBlocks

/-- Request nodes on exactly the fair-comparison path chosen by the tape,
including the branch taken after a failed bounded retry. -/
def requestVisits {α : Type} {d t : ℕ} (tree : CoinPlan α d) (bits : WordTape t) (atNode : ℕ) : ℕ :=
  match tree with
  | .done _=>0
  | .request a den _ _ children=>1+requestVisits (children (CoinPlan.fairAnswer a den t (bits atNode (wordBits den)))) bits (atNode+1)

theorem request_visits {α : Type} {d t : ℕ} (tree : CoinPlan α d) (bits : WordTape t) (atNode : ℕ) :
    requestVisits tree bits atNode≤d:=by
  induction tree generalizing atNode with
  | done=>exact Nat.zero_le _
  | request a den _ _ children ih=>
    have bound:=ih (CoinPlan.fairAnswer a den t (bits atNode (wordBits den))) (atNode+1)
    simp only [requestVisits];omega

def fixedAccessCount (n k cap colors j N tries : ℕ) :=
  (j+1)*(k+1)+(tries+1)*((j+1)*(k*cap+k)+colors*n+j*N)

/-- At most one group of k cutoff loads and one window-rate load per
executed instruction. The separate request-node term allows another
rate load for every individual retry, even within the same replay. -/
theorem initial_access_count {n k cap colors t} (c : CopyCode n k cap colors) (guard : Frame n k cap colors→Bool)
    (lot : CoinPlan (Vector (Finset (Fin n)) colors) (colors*n)) (ss : List (Window k×Request))
    (N : ℕ) (plan : List (Window k×ℕ)) (size : plan.length≤ss.length) (bits : WordTape t) :
    (entryOps (X:=Record n) (advance plan).1).length*(k+1)+(t+1)*requestVisits (initialRegisterTree c guard lot ss N) bits 0≤
      fixedAccessCount n k cap colors ss.length N t:=by
  have path:=request_visits (initialRegisterTree c guard lot ss N) bits 0
  have nOps : (advance plan).1.length≤ss.length+1:=by have h:=advance_budget plan;omega
  have d:(ss.length*(k*cap+k)+colors*n+ss.length*N)≤(ss.length+1)*(k*cap+k)+colors*n+ss.length*N:=by gcongr;omega
  simpa only [entryOps,List.length_map,fixedAccessCount] using
    Nat.add_le_add (Nat.mul_le_mul_right (k+1) nOps) (Nat.mul_le_mul_left (t+1) (path.trans d))

theorem realized_start_count {n k cap colors t} (c : CopyCode n k cap colors) (guard : Frame n k cap colors→Bool)
    (lot : CoinPlan (Vector (Finset (Fin n)) colors) (colors*n)) (ss : List (Window k×Request))
    (N : ℕ) (plan : List (Window k×ℕ)) (seen : plan∈(fairQuotas N t ss).support) (bits : WordTape t) :
    (entryOps (X:=Record n) (advance plan).1).length*(k+1)+(t+1)*requestVisits (initialRegisterTree c guard lot ss N) bits 0≤
      fixedAccessCount n k cap colors ss.length N t:=by
  have hp:=(CoinPlan.fair_support t (planTree N ss N le_rfl)) seen
  rw [planTree_law] at hp
  have eq:plan.length=ss.length:=by simpa using congrArg List.length (drawnPlan_spec ss N plan hp).1
  exact initial_access_count c guard lot ss N plan eq.le bits

theorem next_access_count {n k cap colors t} (c : CopyCode n k cap colors) (guard : Frame n k cap colors→Bool)
    (j N : ℕ) (pc : ClockPC (Window k)) (f : Option (Frame n k cap colors)) (x : Record n)
    (size : (afterOne pc).1.length≤j) (bits : WordTape t) :
    (oneRecordOps pc x).length*(k+1)+(t+1)*requestVisits (nextRegisterTree c guard pc f x) bits 0≤
      fixedAccessCount n k cap colors j N t:=by
  have num : (oneRecordOps pc x).length≤j+1:=by simpa [oneRecordOps,entryOps] using Nat.add_le_add_right size 1
  have path : requestVisits (nextRegisterTree c guard pc f x) bits 0≤(oneRecordOps pc x).length*(k*cap+k):=
    request_visits ..
  have d : (oneRecordOps pc x).length*(k*cap+k)≤(j+1)*(k*cap+k)+colors*n+j*N:=
    (Nat.mul_le_mul_right _ num).trans (by omega)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ num) (Nat.mul_le_mul_left _ (path.trans d))

theorem reached_access_count {n k cap colors t} (c : CopyCode n k cap colors) (guard : Frame n k cap colors→Bool)
    (lot : CoinPlan (Vector (Finset (Fin n)) colors) (colors*n)) (ss : List (Window k×Request))
    (N : ℕ) (xs : List (Record n)) (x : Record n) (bits : WordTape t) :
    let M:=fairCopy c guard lot ss N t
    ∀s∈(M.read M.start xs).support,
      (oneRecordOps s.1 x).length*(k+1)+(t+1)*requestVisits (nextRegisterTree c guard s.1 s.2 x) bits 0≤
        fixedAccessCount n k cap colors ss.length N t:=by
  intro M s reached
  have prior:=fair_prefix_support c guard lot ss N t xs reached
  obtain ⟨_,plan,h,eq⟩:=reached_rows (P:=fun _=>True) guard c lot.law (drawPlan N ss) xs (fun _ _=>trivial) s prior
  have len:plan.length=ss.length:=by simpa using congrArg List.length (drawnPlan_spec ss N plan h).1
  have bound:=clockAt_budget plan xs.length
  rw [←eq,len] at bound
  have tail:=afterOne_budget s.1
  exact next_access_count c guard ss.length N s.1 s.2 x (by omega) bits

/-- A uniform allowance for every initial and single-record public-word
lookup, including all zero-duration boundaries on that transition. -/
theorem public_access_polynomial {W} {τ : ℚ} (t : TuningInput W τ) (I K : ℕ) (per : Polynomial ℕ) :
    ∃P : Polynomial ℕ,∀n h N tries,0<n → N≤n^2 → tries≤K*logBudget n (h+1) →
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let l:=logBudget n (h+1)
    fixedAccessCount n a.K cap a.B a.schedule.length N tries*per.eval l≤P.eval (n+logBudget n h+1):=by
  obtain ⟨J,_,menu⟩:=setup_menu t I
  let a₀:=t.program I 0 scoreDen
  let F:=t.capacityFactor I+1
  have cost : PolyCost (fun x=>per.eval x):=⟨per,fun _=>le_rfl⟩
  obtain ⟨p,fit⟩ : PolyCost (fun x=>fixedAccessCount x a₀.K (F*x) a₀.B (J*x) (x^2) (K*x)*per.eval x):=by
    dsimp only [fixedAccessCount];polycost
  refine ⟨p,?_⟩
  intro n h N tries hn hN tr a cap l
  let x:=n+logBudget n h+1
  have nx:n≤x:=by dsimp [x];omega
  have lx:l≤x:=by dsimp [l,x,logBudget];omega
  have capB:cap≤F*x:=(t.capacity_linear I n hn).trans (Nat.mul_le_mul_left _ nx)
  have jB:a.schedule.length≤J*x:=(menu n (h+1)).2.2.1.trans (Nat.mul_le_mul_left _ lx)
  have nB:=hN.trans (Nat.pow_le_pow_left nx 2)
  have tB:=tr.trans (Nat.mul_le_mul_left _ lx)
  apply le_trans _ (fit x)
  have cp:=polys_mono per lx
  change fixedAccessCount n a₀.K cap a₀.B a.schedule.length N tries*per.eval l≤_
  apply Nat.mul_le_mul _ cp
  change fixedAccessCount n a₀.K cap a₀.B a.schedule.length N tries≤fixedAccessCount x a₀.K (F*x) a₀.B (J*x) (x^2) (K*x)
  unfold fixedAccessCount;gcongr

end MatchingPTAS.Resources.Serial
