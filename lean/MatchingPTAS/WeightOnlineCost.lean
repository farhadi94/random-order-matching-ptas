import MatchingPTAS.WeightPublicComplexity

/-! Maintaining the observed input precision can require moving the current
state on an arrival. There are at most n² arrivals, and a move uses a
constant number of copies of the occupied bits. -/
namespace MatchingPTAS.WeightBlocks

theorem online_cost_envelope (Cs Ct : ℝ) (ds dt k : ℕ) (hs : 0<Cs) (ht : 0<Ct) :
    ∃Cs' Ct' : ℝ,0<Cs' ∧ 0<Ct' ∧
    ∀(n B len peak work newPeak newWork : ℕ) (Λ : ℝ),0<n → 1≤Λ → len≤n*n →
      (peak:ℝ)≤Cs*n*Λ^ds*(B+Λ) → (work:ℝ)≤Ct*((n:ℝ)+B+Λ)^dt →
      newPeak≤k*(peak+B+1) → newWork≤work+k*(len+1+(B+1)^2)*(peak+B+1) →
      (newPeak:ℝ)≤Cs'*n*Λ^ds*(B+Λ) ∧ (newWork:ℝ)≤Ct'*((n:ℝ)+B+Λ)^(max dt (ds+4)) := by
  refine ⟨(k+1:ℝ)*(Cs+1),Ct+3*(k:ℝ)*(Cs+1),by positivity,by positivity,?_⟩
  intro n B len peak work newPeak newWork Λ hn hΛ length space time hp hw
  let x:ℝ:=(n:ℝ)+B+Λ
  let P:ℝ:=(n:ℝ)*Λ^ds*(B+Λ)
  have n1 : (1:ℝ)≤n:=by exact_mod_cast hn
  have x1 : 1≤x:=by dsimp only [x];linarith only [n1,hΛ,Nat.cast_nonneg (α:=ℝ) B]
  have x0:=le_trans zero_le_one x1
  have l0:=le_trans zero_le_one hΛ
  have unit : 1≤(n:ℝ)*Λ^ds:=(one_le_mul_of_one_le_of_one_le n1 (one_le_pow₀ hΛ))
  have width : (B:ℝ)+1≤P:=by
    apply (show (B:ℝ)+1≤B+Λ by linarith only [hΛ]).trans
    exact (le_mul_of_one_le_left (by positivity) unit)
  have positive : 0≤P:=by dsimp only [P];positivity
  have sc : (peak:ℝ)≤Cs*P:=by simpa only [P,mul_assoc] using space
  have live : (peak:ℝ)+B+1≤(Cs+1)*P:=by nlinarith only [sc,width]
  have up : (newPeak:ℝ)≤(k:ℝ)*((peak:ℝ)+B+1):=by exact_mod_cast hp
  have ops : (newWork:ℝ)≤(work:ℝ)+(k:ℝ)*((len:ℝ)+1+(B+1)^2)*((peak:ℝ)+B+1):=by exact_mod_cast hw
  have nx : (n:ℝ)≤x:=by dsimp only [x];linarith only [l0,Nat.cast_nonneg (α:=ℝ) B]
  have lx : Λ≤x:=by dsimp only [x];linarith only [n1,Nat.cast_nonneg (α:=ℝ) B]
  have bx : (B:ℝ)+Λ≤x:=by dsimp only [x];linarith only [n1]
  have room : P≤x^(ds+2):=by
    apply (mul_le_mul (mul_le_mul nx (pow_le_pow_left₀ l0 lx ds) (pow_nonneg l0 _) x0) bx (by positivity) (by positivity)).trans_eq
    rw [pow_add];ring
  have lenSq : (len:ℝ)≤(n:ℝ)*n:=by exact_mod_cast length
  have count : (len:ℝ)+1+(B+1)^2≤3*x^2:=by
    have word : (B:ℝ)+1≤x:=by dsimp only [x];linarith only [n1,hΛ]
    have widthSq:=pow_le_pow_left₀ (by positivity) word 2
    have sq:=mul_le_mul nx nx (Nat.cast_nonneg _) x0
    have atLeast:=one_le_pow₀ (n:=2) x1
    nlinarith only [lenSq,sq,atLeast,widthSq]
  have run:=(mul_le_mul (mul_le_mul_of_nonneg_left count (Nat.cast_nonneg k))
    (live.trans (mul_le_mul_of_nonneg_left room (by positivity))) (by positivity) (by positivity))
  have account : (k:ℝ)*((len:ℝ)+1+(B+1)^2)*((peak:ℝ)+B+1)≤(3*k*(Cs+1))*x^(ds+4):=by
    apply run.trans_eq
    rw [pow_add, pow_add];ring
  have named : (work:ℝ)≤Ct*x^dt:=time
  have t1:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (le_max_left dt (ds+4))) ht.le
  have t2:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (le_max_right dt (ds+4))) (by positivity : (0:ℝ)≤3*k*(Cs+1))
  constructor
  · have c:=up.trans (mul_le_mul_of_nonneg_left live (Nat.cast_nonneg _))
    change _≤(k+1:ℝ)*(Cs+1)*n*Λ^ds*(B+Λ)
    have more : (k:ℝ)*((Cs+1)*P)≤(k+1)*((Cs+1)*P):=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) positive)
    exact (c.trans more).trans_eq (by dsimp only [P];ring)
  · change _≤(Ct+3*k*(Cs+1))*x^(max dt (ds+4))
    nlinarith only [ops,named,account,t1,t2]

end MatchingPTAS.WeightBlocks
