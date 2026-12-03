import MatchingPTAS.WeightHorizonInit
import MatchingPTAS.ResourceSerialPolynomials
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Public horizon initialization uses a polynomial number of operations
in the logarithmic size parameter. The same word width holds every table
entry, the stream counter, and the buffer cap. -/
namespace MatchingPTAS.UnknownLength
open Resources Resources.Serial WeightBlocks LengthGrid

theorem polynomial_power (p : Polynomial ℕ) (x : ℕ) (pos : 0<x) :
    p.eval x≤p.eval 1*x^p.natDegree := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have deg : i≤p.natDegree:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simpa only [one_pow,Nat.mul_one] using Nat.mul_le_mul_left (p.coeff i) (Nat.pow_le_pow_right pos deg)

def horizonInitCost (d D : ℕ) (z : ℕ) :=
  let j:=d*(2*z)
  let v:=j+2
  let w:=(2*D+8)*z
  let size:=j*(gridPowerCost (d+2) (2*z) j+5*v)+5*v
  size+(D*z)^2*(6*w+w*(6*((d+2)+1))+5*w)+((j+2)+w+(D*z)*w)

theorem horizon_init_polynomial (d D : ℕ) : PolyCost (horizonInitCost d D) := by
  unfold horizonInitCost gridPowerCost
  polycost

theorem horizon_startup_words (b : ℕ) (hb : 1<b) :
    let d:=b*b^b
    let f:=1+(1/(b:ℝ))/((b^b:ℕ):ℝ)
    ∃D C E : ℕ,∀n h : ℕ,0<n →
      let Λ:=logBudget n h
      let l:=indexBits (n*n)
      let bound:=d*l
      let t:=bound+2
      let k:=d+2
      let z:=fromNat k d
      let size:=countBankRows (fromNat k (d+1)) z (fromNat l (n*n)) t bound
      let cap:=2*n*(b^b*b*level b n h)
      let J:=bankSize n f
      let w:=D*Λ+D+3*Λ+3
      let grid:=fun i : Fin J=>computeHorizon w z i.val
      val size.result=J ∧ n*n<2^w ∧ cap<2^w ∧ J≤D*Λ ∧ w≤(2*D+8)*Λ ∧
        (∀i,val (grid i).result=lengthAt f i.val) ∧
        size.gates+(∑i,(grid i).gates)+(t+w+J*w)≤C*Λ^E := by
  intro d f
  obtain ⟨D,params⟩:=public_parameters b hb
  obtain ⟨p,polynomial⟩:=horizon_init_polynomial d D
  refine ⟨D,p.eval 1,p.natDegree,?_⟩
  intro n h hn Λ l bound t k z size cap J w grid
  obtain ⟨lp,vertex,edges,_,count,capBound⟩:=params n h hn
  have j : J≤D*Λ:=count
  have lw : l≤2*Λ:=by
    change Nat.log 2 (n*n)+1≤_
    rw [←pow_two]
    exact (square_log n).trans (Nat.mul_le_mul_left _ (by dsimp [Λ,logBudget];omega))
  have jb : bound≤d*(2*Λ):=Nat.mul_le_mul_left _ lw
  have wide : w≤(2*D+8)*Λ:=by
    have more:=Nat.mul_le_mul_left D lp
    dsimp only [w]
    nlinarith only [more,lp]
  have target : n*n<2^w:=edges.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w];omega))
  have capRoom : cap<2^w:=by
    have mult:=Nat.mul_le_mul (Nat.mul_le_mul D.lt_two_pow_self.le vertex) Λ.lt_two_pow_self.le
    have eq : 2^D*2^Λ*2^Λ=2^(D+Λ+Λ):=by simp only [pow_add]
    rw [eq] at mult
    exact capBound.trans_lt (mult.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [w];omega)))
  obtain ⟨sz,cost,_,_⟩:=initialize_length_grid b n hb hn
  have dpos : 0<d:=by dsimp [d];positivity
  have den : val z=d:=fromNat_val _ _ (d.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [k];omega)))
  have ratio : 1+1/(val z:ℝ)=f:=by rw [den];dsimp [d,f];push_cast;ring
  have row (i : Fin J) := compute_horizon w z (den ▸ dpos) i.val (show i.val<w by have:=i.isLt;dsimp [w];omega)
  have run (i : Fin J) : (grid i).gates≤J*(6*w+w*(6*(k+1))+5*w):=(row i).2.le.trans (Nat.mul_le_mul_right _ i.isLt.le)
  have rows : (∑i,(grid i).gates)≤J^2*(6*w+w*(6*(k+1))+5*w):=
    (Finset.sum_le_sum (fun i _=>run i)).trans_eq (by simp [pow_two,Nat.mul_assoc])
  refine ⟨sz,target,capRoom,j,wide,fun i=>(row i).1.trans (congrArg (fun y=>lengthAt y i.val) ratio),?_⟩
  change size.gates≤bound*(gridPowerCost k l bound+5*t)+5*t at cost
  apply (Nat.add_le_add_right (Nat.add_le_add cost rows) _).trans
  apply le_trans _ ((polynomial Λ).trans (polynomial_power p Λ lp))
  dsimp only [horizonInitCost,gridPowerCost,k,t]
  gcongr

end MatchingPTAS.UnknownLength
