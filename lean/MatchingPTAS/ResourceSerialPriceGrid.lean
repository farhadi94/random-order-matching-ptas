import MatchingPTAS.ResourceSerialGrid

namespace MatchingPTAS.Resources.Serial
open Price Improvement

theorem cast_deficit (V w y z : ℕ) :
    (deficit V w y z:ℤ)=max ((w:ℤ)*V-y-z) 0 := by
  unfold deficit;rw [←Nat.cast_mul];omega

def gridBits {n k cap a u} (ids : n≤2^a) (bank : Bank n k cap) (units : Record n→ℕ)
    (B : Finset (Edge n)) (W Q S M K : ℕ) : ℕ→Fin n→WithGates (Word u)
  | 0,_=>⟨fromNat u 0,0⟩
  | t+1,x=>
    let old:=gridBits ids bank units B W Q S M K t
    let center:=old x
    let V:=(Q^2)^t
    let contributions:=gridTerm ids bank units old V x center.result
    let tot:=weightsSum contributions u (edgeArray B) (fromNat u 0) 0
    let step:=readROM (rom3 (o:=u) (fun y z _=>clampPrice W Q S M K V y z))
      (join center.result (join tot.result (fromNat u 0)))
    ⟨step.result,center.gates+tot.gates+step.gates⟩

def gridBudget (k cap a u D : ℕ) : ℕ→ℕ
  | 0=>0
  | t+1=>let previous:=gridBudget k cap a u D t
         previous+D*(termCost k cap a u previous+5*u)+romCost u

set_option maxHeartbeats 800000 in
theorem grid_bits {n k cap a u} (ids : n≤2^a) (bank : Bank n k cap)
    (units : Record n→ℕ) (B : Finset (Edge n)) (W Q S M K D t : ℕ)
    (size : B.card≤D) (bounded : ∀e∈B,retainedWeight bank units e≤W)
    (repr : ∀i≤t,max W ((D+1)*(W+1)*(Q^2)^i)<2^u) (x : Fin n) :
    let job:=gridBits ids bank units B W Q S M K t x (u:=u)
    ((val job.result:ℕ):ℤ)=gridIter B (retainedWeight bank units) W Q S M K t x ∧
    job.gates≤gridBudget k cap a u D t := by
  induction t generalizing x with
  | zero=>simp [gridBits,gridIter,gridBudget,fromNat_val _ _ (Nat.two_pow_pos u)]
  | succ t ih=>
    let old:=gridBits ids bank units B W Q S M K t (u:=u)
    let wt:=retainedWeight bank units
    let V:=(Q^2)^t
    let P:=gridBudget k cap a u D t
    let y:=gridIter B wt W Q S M K t
    let c:=gridTerm ids bank units old V x (old x).result
    let tot:=weightsSum c u (edgeArray B) (fromNat u 0) 0
    have eq (v : Fin n) : (val (old v).result:ℤ)=y v:=(ih (fun i hi=>repr i (Nat.le_trans hi (Nat.le_succ _))) v).1
    have prev (v : Fin n) : (old v).gates≤P:=(ih (fun i hi=>repr i (Nat.le_trans hi (Nat.le_succ _))) v).2
    have uw : W<2^u:=(le_max_left ..).trans_lt (repr t (Nat.le_succ _))
    have cap0 : D*(W*V)<2^u:=by
      apply lt_of_le_of_lt _ ((le_max_right ..).trans_lt (repr t (Nat.le_succ _)))
      dsimp [V];rw [←Nat.mul_assoc];gcongr <;> omega
    have pad : W≤(D+1)*(W+1):=(Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have rw0 : W*V<2^u:=by
      apply lt_of_le_of_lt _ ((le_max_right ..).trans_lt (repr t (Nat.le_succ _)))
      exact Nat.mul_le_mul_right _ pad
    have ter (e : Edge n) (he : e∈B) := grid_term ids bank units old V W P x (old x).result e (bounded e he) uw rw0 prev
    have zer:=fromNat_val u 0 (Nat.two_pow_pos u)
    obtain ⟨value,work⟩:=weights_sum c (edgeArray B) (fromNat u 0) 0 (W:=W*V) (H:=termCost k cap a u P)
      (fun e he=>(ter e (mem_edgeArray.mp he)).2.2) (fun e he=>(ter e (mem_edgeArray.mp he)).2.1)
      (by rw [zer,Nat.zero_add,length_edgeArray];exact (Nat.mul_le_mul_right _ size).trans_lt cap0)
    change val tot.result=_ at value
    have arr : (edgeArray B).toFinset=B:=by ext; simp
    rw [zer,Nat.zero_add,list_value _ _ (by simp [edgeArray]),arr] at value
    let deficits:=∑e∈incidentEdges B x,max ((wt e:ℤ)*V-y x-y (otherEndpoint x e)) 0
    have scalar : (val tot.result:ℤ)=deficits:=by
      rw [value];unfold Improvement.value;push_cast
      simp only [deficits,incidentEdges,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro e he
      have ef:=(ter e he).1
      change (c e).result=_ at ef
      rw [ef];split_ifs with h
      · rw [cast_deficit,eq,eq]
      · rfl
    have outEq : (clampPrice W Q S M K V (val (old x).result) (val tot.result):ℤ)=
      gridIter B wt W Q S M K (t+1) x:=by
      have h0 : 0≤(W:ℤ)*(V*Q^2:ℕ):=by positivity
      simp only [clampPrice,eq,scalar]
      rw [Int.toNat_of_nonneg (le_min h0 (le_max_right ..))]
      rfl
    have outFit : clampPrice W Q S M K V (val (old x).result) (val tot.result)<2^u:=by
      have hi:=(gridIter_range B wt W Q S M K (t+1) x).2
      rw [←outEq] at hi
      have small : W*(Q^2)^(t+1)<2^u:=by
        apply lt_of_le_of_lt _ ((le_max_right ..).trans_lt (repr (t+1) le_rfl))
        exact Nat.mul_le_mul_right _ pad
      exact_mod_cast (lt_of_le_of_lt hi (by exact_mod_cast small) : _ < (2:ℤ)^u)
    obtain ⟨r,rc⟩:=rom_three (o:=u) (fun a b _=>clampPrice W Q S M K V a b) (old x).result tot.result (fromNat u 0) outFit
    refine ⟨(congrArg ((↑):ℕ→ℤ) r).trans outEq,?_⟩
    change (old x).gates+tot.gates+_≤P+D*(termCost k cap a u P+5*u)+romCost u
    have tw : tot.gates≤D*(termCost k cap a u P+5*u):=by
      apply work.trans;rw [Nat.zero_add,length_edgeArray];gcongr
    exact Nat.add_le_add (Nat.add_le_add (prev x) tw) rc

end MatchingPTAS.Resources.Serial
