import MatchingPTAS.ResourceSerialReplayScratch

/-! Linear dependence on the physical vertex count and capacity for the
serial control registers. Stage-address tables contribute only an additive
term, cubic in the stage count times the output-word width. -/
namespace MatchingPTAS.Resources.Serial

theorem frame_shape_formula (n k cap b B v w u : ℕ) :
    frameShape n k cap b B v w u=
      n*((b+k)*(v+1)+k*(3*w+2*u+v+5))+k*(6+u)+2*k*(2*v+2*B+1)*cap := by
  unfold frameShape slotCapacity;ring

def transientPanel (n k cap v B w u : ℕ) :=
  ((1+(v+v+(B+B)))*(k*cap))*6+16*n*(v+2*w+u+6)+k*(v+u+4)

def adminSpace (n k cap b v B w u S rate : ℕ) :=
  2*frameShape n k cap b B v w u+transientPanel n k cap v B w u+k*peakRateWords S rate

theorem admin_linear (n k cap b v B w u S o C : ℕ) (hn : 0<n) (capacity : cap≤C*n) :
    adminSpace n k cap b v B w u S o≤n*(2*frameShape 1 k C b B v w u+
      transientPanel 1 k C v B w u)+k*peakRateWords S o := by
  unfold adminSpace transientPanel
  rw [frame_shape_formula,frame_shape_formula]
  have one : 1≤n:=hn
  have const1 : k*(6+u)≤n*(k*(6+u)):=by simpa using Nat.mul_le_mul_right (k*(6+u)) one
  have const2 : k*(v+u+4)≤n*(k*(v+u+4)):=by simpa using Nat.mul_le_mul_right (k*(v+u+4)) one
  have rows1:=Nat.mul_le_mul_left (2*k*(2*v+2*B+1)) capacity
  have rows2:=Nat.mul_le_mul_left ((1+(v+v+(B+B)))*k*6) capacity
  nlinarith only [const1,const2,rows1,rows2]

def physicalHeadroom (L k C b B s a : ℕ) :=
  2*frameShape 1 k C b B L (a*L^2) (a*L)+transientPanel 1 k C L B (a*L^2) (a*L)+
    k*(16*(s*L+1)^3*(a*L^2)+(3*(s*L+1)+2)*(a*L^2)+2*(a*L^2)+3*(s*L+1))

theorem tuned_admin_space (n k cap b v B w u S o C L s a : ℕ) (hn : 0<n) (capacity : cap≤C*n)
    (vertex : v≤L) (wide : w≤a*L^2) (stamp : u≤a*L) (stages : S≤s*L) (rates : o≤a*L^2) :
    adminSpace n k cap b v B w u S o≤n*physicalHeadroom L k C b B s a := by
  have frame : frameShape 1 k C b B v w u≤frameShape 1 k C b B L (a*L^2) (a*L):=by
    rw [frame_shape_formula,frame_shape_formula];gcongr
  have tmp : transientPanel 1 k C v B w u≤transientPanel 1 k C L B (a*L^2) (a*L):=by unfold transientPanel;gcongr
  have rom:=(departure_space S o (fun _ _ _=>0) (fun _ _ _=>0)).2
  have addr : wordBits (S+1)≤s*L+1:=by
    apply le_trans _ (Nat.add_le_add_right stages 1)
    unfold wordBits;split
    · omega
    · simpa using Nat.add_le_add_right (Nat.log_le_self 2 S) 1
  have up : peakRateWords S o ≤ 16*(s*L+1)^3*(a*L^2)+(3*(s*L+1)+2)*(a*L^2)+2*(a*L^2)+3*(s*L+1):=rom.trans (by gcongr)
  apply (admin_linear n k cap b v B w u S o C hn capacity).trans
  unfold physicalHeadroom
  conv_rhs => rw [Nat.mul_add n]
  exact Nat.add_le_add (Nat.mul_le_mul_left n (Nat.add_le_add (Nat.mul_le_mul_left 2 frame) tmp))
    ((Nat.mul_le_mul_left k up).trans (by simpa using Nat.mul_le_mul_right _ hn))

end MatchingPTAS.Resources.Serial
