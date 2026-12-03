import MatchingPTAS.ResourceSerialTupleSpace

namespace MatchingPTAS.Resources.Serial
open CausalCall QFormula Finset

/-- Near-linear memory for the actual known-range root engine. One may
retain all outputs of a currently executing tuple circuit, all cached
queries, and the outer register allocation at the same time. The
horizon N and retry count do not occur in the bound. -/
theorem tuned_score_envelope {W} {τ : ℚ} (t : TuningInput W τ) (I u l B Z Y q Q L : ℕ) :
    ∃P : Polynomial ℕ,∀n h,0<n→let a:=t.program I n scoreDen;let Λ:=logBudget n h;let cap:=t.capacity I n
      ∀j i,let D:=(installedKernel a j i).support;let w:=Y*(Λ+1);let z:=Z+Λ+1
      let H:=originalCallbackSpace (a.recipes j) n cap Λ B D u z
      let out:=Q*Λ^2+2+L*Λ
      originalScoreRoom (a.recipes j) D u l n cap Λ z w (q*Λ) out B+
        (positionGates cap D l H w D+lookupBudget D Λ+(cap+1)*(2*B+1))≤n*P.eval Λ:=by
  let O:=Q+2+L
  obtain ⟨C,work⟩:=tuned_original_scratch t I u l B Z Y q O
  let base:=t.program I 0 scoreDen
  let V:=t.capacityFactor I+1
  let degree:=fun j : Fin base.K=>(installedKernel base j 0).support
  let poly:=fun j=>Classical.choose (tuple_headroom (degree j) l V B Y C)
  let X:=Polynomial.X (R:=ℕ)
  let tot:Polynomial ℕ:=Polynomial.C C*(X+1)^2+∑j,poly j
  refine ⟨tot,?_⟩
  intro n h hn a Λ cap j i D w z H out
  have exact:=work n h hn j i
  have callbackIncluded : H≤originalScoreRoom (a.recipes j) D u l n cap Λ z w (q*Λ) (O*(Λ+1)^2) B:=
    Nat.le_add_left _ _
  have cf:H≤C*n*(Λ+1)^2:=callbackIncluded.trans exact
  have oo:out≤O*(Λ+1)^2:=by
    unfold O;dsimp[out];nlinarith only [Nat.zero_le (Q*Λ),Nat.zero_le (L*Λ^2),Nat.zero_le (Λ^2),Nat.zero_le Λ]
  have m:originalScoreRoom (a.recipes j) D u l n cap Λ z w (q*Λ) out B≤C*n*(Λ+1)^2:=by
    apply le_trans _ exact
    unfold originalScoreRoom;gcongr
  have p:=Classical.choose_spec (tuple_headroom (degree j) l V B Y C) n cap Λ H hn (t.capacity_linear I n hn) cf
  have ge : (poly j).eval Λ≤∑j,(poly j).eval Λ:=single_le_sum (f:=fun j=>(poly j).eval Λ) (fun _ _=>Nat.zero_le _) (mem_univ j)
  have second:=p.trans (Nat.mul_le_mul_left n ge)
  exact (Nat.add_le_add m second).trans_eq (by simp [tot,X,Polynomial.eval_finsetSum];ring)

end MatchingPTAS.Resources.Serial
