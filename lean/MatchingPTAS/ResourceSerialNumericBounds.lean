import MatchingPTAS.ResourceSerialNumericEnvelope

namespace MatchingPTAS.Resources.Serial
variable (s : CopyShape) (P : Polynomial ℕ)

theorem CopyShape.work_inputs (n Λ t N cap win H : ℕ) (capBound : cap≤s.capacity*n) (hN : N≤n^2)
    (calendar : win≤s.windows*Λ) (score : H≤P.eval (n+cap+Λ+s.labels+(s.address+Λ+1)+s.coefficient*(Λ+1)+(s.grid*Λ^2+2+s.rounding*Λ))) :
    let x:=n+Λ+t+1
    let y:=s.controlArgument x
    let X:=y+P.eval y
    (n≤X ∧ s.slots≤X ∧ cap≤X ∧ Λ≤X ∧ s.labels≤X ∧ s.toll≤X ∧ s.grid*Λ^2+2+s.rounding*Λ≤X ∧ s.stages*Λ+1≤X ∧
      s.rates*Λ^2+1≤X ∧ wordBits (s.slots*cap+cap+1)≤X ∧ wordBits (s.stages*Λ+3)≤X ∧ H≤X) ∧
    (n≤X ∧ s.slots≤X ∧ cap≤X ∧ N≤X ∧ s.colors≤X ∧ win≤X ∧ (s.windows+3)*Λ≤X ∧ t≤X ∧ s.ticket*Λ^2≤X) ∧ s.rates*Λ^2≤X:=by
  intro x y X
  have hn : n≤x:=by dsimp [x];omega
  have hl : Λ≤x:=by dsimp [x];omega
  have ht : t≤x:=by dsimp [x];omega
  have arg : n+cap+Λ+s.labels+(s.address+Λ+1)+s.coefficient*(Λ+1)+(s.grid*Λ^2+2+s.rounding*Λ)≤s.scoreArgument x:=by
    dsimp [scoreArgument];gcongr;exact capBound.trans (Nat.mul_le_mul_left _ hn)
  have toY : s.scoreArgument x≤y:=by dsimp only [y,controlArgument];omega
  have cost:=score.trans (polys_mono P (arg.trans toY))
  have cc : s.slots*cap+cap+1≤(s.slots+1)*s.capacity*x+1:=by
    have a:=capBound.trans (Nat.mul_le_mul_left _ hn)
    calc _=(s.slots+1)*cap+1:=by ring
         _≤(s.slots+1)*(s.capacity*x)+1:=by gcongr
         _=_:=by ring
  have count:=(CopyShape.bounded_wordBits _).trans cc
  have stage : s.stages*Λ+3≤s.stages*x+3:=by gcongr
  have address:=(CopyShape.bounded_wordBits _).trans stage
  have num:=hN.trans (Nat.pow_le_pow_left hn 2)
  have wl:=calendar.trans (Nat.mul_le_mul_left _ hl)
  have qw:=Nat.mul_le_mul_left (s.windows+3) hl
  have qg:=Nat.mul_le_mul_left s.ticket (Nat.pow_le_pow_left hl 2)
  have major:=Nat.mul_le_mul_left s.rates (Nat.pow_le_pow_left hl 2)
  have stage':=Nat.mul_le_mul_left s.stages hl
  have columns : s.grid*Λ^2+2+s.rounding*Λ≤s.grid*x^2+2+s.rounding*x:=by gcongr
  have caps:=capBound.trans (Nat.mul_le_mul_left _ hn)
  dsimp only [X,y,controlArgument,scoreArgument] at *
  simp only [Nat.cast_id] at *
  omega

theorem CopyShape.admin_bound (n Λ cap win : ℕ) (pos : 0<Λ) (hn : 0<n) (capBound : cap≤s.capacity*n)
    (cal : win≤s.windows*Λ) :
    let q:=(s.windows+3)*Λ
    let z:=s.grid*Λ^2+2+s.rounding*Λ
    let u:=wordBits (s.stages*Λ+3)
    let s₀:=(q+q+1)+(q+q+1)*win+1
    s₀+adminSpace n s.slots cap s.colors Λ s.labels z u (s.stages*Λ) (s.rates*Λ^2+1) ≤
      n*s.storagePolynomial Λ:=by
  intro q z u s₀
  have wide : z≤s.limbs*Λ^2:=by dsimp [z,limbs];nlinarith only [pos,Nat.mul_le_mul_left s.rounding (Nat.le_self_pow (by omega : 2≠0) Λ)]
  have small : u≤s.limbs*Λ:=by
    apply (CopyShape.bounded_wordBits _).trans
    dsimp [limbs];nlinarith only [pos]
  have ratios : s.rates*Λ^2+1≤s.limbs*Λ^2:=by dsimp [limbs];nlinarith only [pos,Nat.mul_self_le_mul_self pos]
  have space:=tuned_admin_space n s.slots cap s.colors Λ s.labels z u (s.stages*Λ) (s.rates*Λ^2+1) s.capacity Λ s.stages s.limbs
    hn capBound le_rfl wide small le_rfl ratios
  have clk : s₀≤(2*q+1)*(1+s.windows*Λ)+1:=by
    dsimp only [s₀];have:=Nat.mul_le_mul_left (q+q+1) cal;nlinarith
  have per : s₀≤n*((2*q+1)*(1+s.windows*Λ)+1):= by
    apply clk.trans
    calc _=1*((2*q+1)*(1+s.windows*Λ)+1):=by simp
         _≤_:=Nat.mul_le_mul_right _ hn
  have joined:=Nat.add_le_add per space
  rw [←s.panel_value,←Nat.mul_add] at joined
  exact joined

end MatchingPTAS.Resources.Serial
