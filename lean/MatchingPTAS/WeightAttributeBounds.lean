import MatchingPTAS.WeightRouterOriginalExecution
import MatchingPTAS.WeightInputMeter
import MatchingPTAS.ResourceSerialPolynomials

/-! The original-label table and the current input converter can reside
beside the rounded router. Space is linear in the precision of a label.
The pass uses only a polynomial number of scans. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial

theorem attribute_space_bound (n B v U m : ℕ) (hn : 0<n) (hv : 0<v) (bound : m≤n*U) :
    attributeStored v B m+attributeSpace v B m+(13*B+5+2*v) ≤ 96*n*(B+v)*(U+1) := by
  let z:=B+v
  let t:=n*(U+1)
  have zp : 1≤z:=by dsimp [z];omega
  have tp : 1≤t:=Nat.mul_pos hn (Nat.succ_pos _)
  have rows : m+1≤t:=by dsimp [t];rw [Nat.mul_add,Nat.mul_one];omega
  have ml : m≤t:=by omega
  have label : 2*v+2*B+1≤3*z:=by dsimp [z];omega
  have copy : v+v+(B+B)+1≤3*z:=by dsimp [z];omega
  have address : v+v+1≤3*z:=by dsimp [z];omega
  have gate : 6*v+1≤7*z:=by dsimp [z];omega
  have fields : v+B+1≤2*z:=by dsimp [z];omega
  have inW : 13*B+5+2*v≤18*z:=by dsimp [z];omega
  have estimated : attributeStored v B m+attributeSpace v B m+(13*B+5+2*v)≤
      3*z*t+(3*(3*z*t)+(3*z)*t+(7*z)*t+t+8*(2*z))+18*z:=by
    dsimp only [attributeStored,attributeSpace];gcongr
  have ints : z≤z*t:=by simpa using Nat.mul_le_mul_left z tp
  have count : t≤z*t:=by simpa using Nat.mul_le_mul_right t zp
  apply estimated.trans
  change _≤96*n*z*(U+1)
  rw [show 96*n*z*(U+1)=96*z*t by dsimp [t];ring]
  nlinarith only [ints,count]

theorem attribute_time_bound (Z d : ℕ) :
    ∃p : Polynomial ℕ,∀n B h m : ℕ,let Λ:=logBudget n h
      m≤Z*n*Λ^d →
      n^2*(attributeWork Λ m+attributeTraffic Λ B m+inputWork B Λ)≤p.eval (n+B+Λ+1) := by
  let f:=fun x : ℕ=>Z*x*x^d
  have poly : PolyCost (fun x=>x^2*(attributeWork x (f x)+attributeTraffic x x (f x)+inputWork x x)):=by
    dsimp only [f,attributeWork,attributeTraffic,attributeTransfers,inputWork];polycost
  obtain ⟨p,bill⟩:=poly
  refine ⟨p,?_⟩
  intro n B h m Λ bound
  let x:=n+B+Λ+1
  have nx : n≤x:=by dsimp [x];omega
  have bx : B≤x:=by dsimp [x];omega
  have vx : Λ≤x:=by dsimp [x];omega
  have count : m≤f x:=bound.trans <| Nat.mul_le_mul (Nat.mul_le_mul_left Z nx) (Nat.pow_le_pow_left vx d)
  apply le_trans _ (bill x)
  dsimp only [attributeWork,attributeTraffic,attributeTransfers,inputWork]
  gcongr
end MatchingPTAS.WeightBlocks
