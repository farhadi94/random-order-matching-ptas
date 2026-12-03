import MatchingPTAS.ResourceSerialOriginalLinear
import MatchingPTAS.ResourceSerialFormulaStack
import MatchingPTAS.ResourceSerialQueryMemory
import MatchingPTAS.ResourceSerialGridWorkspace

namespace MatchingPTAS.Resources.Serial
open CausalCall QFormula
/-- Numbers of simultaneous rows and arithmetic registers during a tuple
query, including two scans of the original input pool, the old and next
neighborhood, the cached truth table, the arithmetic stack, the tuple
cursor and the integer result conversion. The whole Boolean callback is
allowed to retain every one of its intermediate gates. -/
def originalScoreRoom {k b} (r : TestRecipe k b) (D u l : ℕ) (n cap v z w q out B : ℕ) :=
  (6*(cap+1)+4*(n+1))*(v+1)+(2*k*cap+1)*2^D+
  (tableSize D+1)*tripleWidth ((l+1)*tableSize D+1)+
  (D+4)*(w+D+2)+12*(w+D+2+q+out+out+1)+originalCallbackSpace r n cap v B D u z

theorem original_score_space {k b} (r : TestRecipe k b) (D u l B V Z Y Q O : ℕ) :
    ∃C : ℕ,∀n cap Λ,0<n→cap≤V*n→
    originalScoreRoom r D u l n cap Λ (Z+Λ+1) (Y*(Λ+1)) (Q*Λ) (O*(Λ+1)^2) B≤C*n*(Λ+1)^2:=by
  obtain ⟨fee,pay⟩:=original_linear r D u B
  let f:=(tableSize D+1)*tripleWidth ((l+1)*tableSize D+1)
  let A:=V+Z+3
  let c:=(6*(V+1)+8)+(2*k*V+1)*2^D+f+(D+4)*(Y+D+2)+12*(Y+D+2+Q+O+O+1)+fee*A
  refine ⟨c,?_⟩;intro n cap Λ hn hc
  let t:=(Λ+1)^2
  let N:=n*t
  have pos:1≤N:=Nat.mul_pos hn (Nat.pow_pos (Nat.succ_pos _))
  have high:n≤N:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have ta:Λ+1≤t:=by dsimp[t];rw [pow_two];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have tm:n*(Λ+1)≤N:=Nat.mul_le_mul_left _ ta
  have tl:Λ+1≤N:=ta.trans (Nat.le_mul_of_pos_left _ hn)
  have lm:Λ≤N:=(Nat.le_succ _).trans tl
  have one: N≤A*N:=Nat.le_mul_of_pos_left _ (by dsimp[A];omega)
  have smallV:V*N≤A*N:=Nat.mul_le_mul_right _ (by dsimp[A];omega)
  have low:cap*Λ≤V*N:=by
    calc cap*Λ≤(V*n)*(Λ+1):=Nat.mul_le_mul hc (Nat.le_succ _)
         _=V*(n*(Λ+1)):=Nat.mul_assoc ..
         _≤V*N:=Nat.mul_le_mul_left V tm
  have za:Z+Λ+1≤A*N:=by
    have z:Z≤Z*N:=Nat.le_mul_of_pos_right _ pos
    dsimp [A];rw [Nat.add_mul,Nat.add_mul];omega
  have job:=pay n cap Λ (Z+Λ+1) (A*N) (pos.trans one) (lm.trans one) za
    ((Nat.mul_le_mul_left n (Nat.le_succ _)).trans (tm.trans one)) (low.trans smallV) (hc.trans ((Nat.mul_le_mul_left V high).trans smallV))
  have cp:(cap+1)*(Λ+1)≤(V+1)*N:=by
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_right _ hc).trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ tm)) tl
  have np:(n+1)*(Λ+1)≤2*N:=by rw [Nat.add_mul,Nat.one_mul];omega
  have cc:cap≤V*N:=hc.trans (Nat.mul_le_mul_left _ high)
  have lit:f≤f*N:=Nat.le_mul_of_pos_right _ pos
  have bus: Λ+1≤N:=tl
  have wd:=Nat.mul_le_mul_left Y bus
  have qs:=Nat.mul_le_mul_left Q lm
  have os:=Nat.mul_le_mul_left O (Nat.le_mul_of_pos_left t hn)
  have masks : (2*k*cap+1)*2^D≤((2*k*V+1)*2^D)*N:=by
    have ec:=Nat.mul_le_mul_left (2*k) cc
    have raw : 2*k*cap+1≤(2*k*V+1)*N:=(Nat.add_le_add ec pos).trans_eq (by ring)
    exact (Nat.mul_le_mul_right _ raw).trans_eq (by ring)
  have words:Y*(Λ+1)+D+2≤(Y+D+2)*N:=by
    have d:=Nat.le_mul_of_pos_right D pos
    rw [Nat.add_mul,Nat.add_mul];omega
  have grid:Y*(Λ+1)+D+2+Q*Λ+(O*t)+(O*t)+1≤(Y+D+2+Q+O+O+1)*N:=by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add words qs) os) os) pos).trans_eq (by ring)
  have edges:(6*(cap+1)+4*(n+1))*(Λ+1)≤(6*(V+1)+8)*N:=by
    rw [Nat.add_mul,Nat.add_mul];exact Nat.add_le_add ((by ring : 6*(cap+1)*(Λ+1)=6*((cap+1)*(Λ+1))).le.trans
      ((Nat.mul_le_mul_left 6 cp).trans_eq (by ring))) ((by ring : 4*(n+1)*(Λ+1)=4*((n+1)*(Λ+1))).le.trans
      ((Nat.mul_le_mul_left 4 np).trans_eq (by ring)))
  have reg:=(Nat.mul_le_mul_left (D+4) words).trans_eq (Nat.mul_assoc ..).symm
  have wide:=(Nat.mul_le_mul_left 12 grid).trans_eq (Nat.mul_assoc ..).symm
  have call:=job.trans_eq (Nat.mul_assoc ..).symm
  have total:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add edges masks) lit) reg) wide) call
  exact total.trans_eq (by dsimp only [c,N,t];ring)
end MatchingPTAS.Resources.Serial
