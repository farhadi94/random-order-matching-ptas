import MatchingPTAS.WeightEndToEndSpace
import MatchingPTAS.WeightPublicParameters

/-! The persistent-space theorem on original arbitrary-precision inputs.
Only the storage of the individual configured fixed-horizon copies is
supplied as an input to this composition. -/
namespace MatchingPTAS.WeightBlocks
open Resources UnknownLength

private theorem fallback_width (n Λ W C A T w : ℕ) (hn : 0<n) (hΛ : 0<Λ) (threshold : T≤A*Λ^C)
    (copy : w≤A*n*Λ^C*(W+Λ)) :
    max (3*Λ+(1+((Λ+Λ)+(W+W)+1)*(2*n*T))) w≤(6*A+4)*n*Λ^C*(W+Λ) := by
  let X := n*Λ^C*(W+Λ)
  have pos : 0<n*Λ^C := by positivity
  have bound : W+Λ≤X := by simpa [X,mul_comm] using Nat.mul_le_mul_right (W+Λ) pos
  have record : (Λ+Λ)+(W+W)+1≤3*(W+Λ) := by omega
  have len : 2*n*T≤2*n*(A*Λ^C) := Nat.mul_le_mul_left _ threshold
  have both := (Nat.mul_le_mul record len).trans_eq (show 3*(W+Λ)*(2*n*(A*Λ^C))=6*A*X by dsimp [X];ring)
  have form : (6*A+4)*n*Λ^C*(W+Λ)=(6*A+4)*X := by dsimp [X];ring
  have c : w≤A*X := by simpa [X,Nat.mul_assoc] using copy
  rw [form];apply max_le
  · nlinarith only [both,bound,hΛ]
  · exact c.trans (Nat.mul_le_mul_right _ (by omega))

theorem persistent_space (b A C : ℕ) (hb : 20≤b) (exp : 0<C) :
    ∃K : ℕ, ∀{n : ℕ}, 0<n → ∀B h T shortRadius endRadius : ℕ,
    let Λ := logBudget n h
    let W := b^b
    T≤A*Λ^C → ∀big : ℕ→Labeled n,
    (∀j,j≤n*n → Nonempty (InputStates (big j).core W (n*n) ↪ Fin (2^(A*n*Λ^C*(W+Λ))))) →
    let M := wrapped hb n T shortRadius endRadius h big
    Nonempty (InputStates M B (n*n) ↪ Fin (2^(K*n*Λ^(C+2)*(B+Λ)))) := by
  obtain ⟨D,schedule⟩ := public_parameters b (by omega)
  let A' := D+6*A+4
  obtain ⟨K,arith⟩ := wrapper_space b (b^b) A' C D
  refine ⟨K,?_⟩
  intro n hn B h T shortRadius endRadius Λ W threshold big physical M
  obtain ⟨pos,ids,length,clock,count,capacity⟩ := schedule n h hn
  let w := A*n*Λ^C*(W+Λ)
  let q := 3*Λ
  let cap := 2*n*(W*b*level b n h)
  let top := max (q+(1+((Λ+Λ)+(W+W)+1)*(2*n*T))) w
  have X : Λ≤Λ^C := by simpa only [pow_one] using Nat.pow_le_pow_right pos exp
  have lim : cap≤A'*n*Λ^C := capacity.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by dsimp [A'];omega)) X)
  have smaller := fallback_width n Λ W C A T w hn pos threshold le_rfl
  have topLim : top≤A'*n*Λ^C*(W+Λ) := smaller.trans (by dsimp [A'];gcongr;omega)
  have base : Nat.log 2 n+1≤Λ := by dsimp [Λ,logBudget];omega
  let d := bankSize n (1+(1/(b:ℝ))/(W:ℝ))
  have estimate := arith n Λ B Λ q d cap top hn pos (by omega) base le_rfl clock count lim topLim
  obtain ⟨map⟩ := wrapped_capacity hb hn ids length B T shortRadius endRadius h w big physical
  exact ⟨map.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) estimate))⟩

end MatchingPTAS.WeightBlocks
