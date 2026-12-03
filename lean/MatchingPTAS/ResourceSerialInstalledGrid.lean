import MatchingPTAS.ResourceSerialInstalled
import MatchingPTAS.ResourceSerialStageWord

namespace MatchingPTAS.Resources.Serial
open CausalCall

variable {O I W : ℕ} {τ : ℚ}

noncomputable def installedSign {n cap a} (ids : n≤2^a) (p : ProgramRecipe O I W τ)
    (j : Fin p.K) (i : ℕ) (s : Frame n p.K cap p.B) (rows : List (Record n)) (x : Fin n) (B u z w l : ℕ) :=
  let g:=installedKernel p j i
  let cb:=answerCircuit ids W B u z (p.recipes j) inputUnits s.colors s.censors s.boxes rows x
  let labels:=uniqueEdges ids (rows.map Record.edge)
  let near:=rootRows ids labels.result x g.radius
  let score:=stageWord near.result g.support g.inner g.common l (rootPolynomial g) cb (fromNat w g.d)
  WithGates.mk score.result (labels.gates+near.gates+score.gates)

theorem installed_sign {n cap a} (ids : n≤2^a) (p : ProgramRecipe O I W τ)
    (j : Fin p.K) (i : ℕ) (s : Frame n p.K cap p.B) (rows : List (Record n)) (x : Fin n) (B u z w l : ℕ) :
    let D:=(installedKernel p j i).support
    let bits:=installedBits ids p j i s rows x B u z w l
    let v:=installedSign ids p j i s rows x B u z w l
    termValue v.result=bits.1 ∧ v.gates=bits.2+(D+1)*(10*(w+D+2))+(16*(w+D+2)+1) := by
  let g:=installedKernel p j i
  let cb:=answerCircuit ids W B u z (p.recipes j) inputUnits s.colors s.censors s.boxes rows x
  let labels:=uniqueEdges ids (rows.map Record.edge)
  let near:=rootRows ids labels.result x g.radius
  obtain ⟨eq,c⟩:=stage_word near.result g.support g.inner g.common l (rootPolynomial g) cb (fromNat w g.d)
  refine ⟨eq,?_⟩
  unfold installedSign installedBits rootCircuit
  dsimp only
  rw [show (stageWord ..).gates=_ from c]
  simp only [Nat.add_assoc,g,cb,near,labels]

/-- Connect the installed score to the signed integer register used for
the two endpoint writes. The common scale is public at the current stage. -/
theorem installed_grid {n cap a q d} (ids : n≤2^a) (p : ProgramRecipe O I W τ)
    (j : Fin p.K) (i : ℕ) (s : Frame n p.K cap p.B) (rows : List (Record n)) (x : Fin n) (B u z w l out : ℕ)
    (num den : Word q) (grid : Word d) (hd : 0<val den) (target : ℤ)
    (fits : target.natAbs<2^out) (coreG : ℕ) :
    let g:=installedKernel p j i
    let coeff:=g.increment/(g.common:ℚ)/g.candidate
    let inner:=installedBits ids p j i s rows x B u z w l
    let actual:=(p.code (cap:=cap) inputUnits).score s.colors s.censors s.boxes j i rows x
    let D:=g.support
    let word:=installedSign ids p j i s rows x B u z w l
    let done:=commonGrid out word.result num den grid
    (g.increment*((inner.1:ℚ)/g.common/g.candidate)=actual ∧ inner.2≤coreG) →
    (coeff=(val num:ℚ)/(val den:ℚ)) →
    ((target:ℚ)=actual*(val grid:ℚ)) →
    termValue done.result=target ∧ word.gates+done.gates≤coreG+(D+1)*(10*(w+D+2))+(16*(w+D+2)+1)+
      (q*(10*(w+D+2+q))+d*(10*(w+D+2+q+d))+(w+D+2+q+d)*(6*(q+1))) := by
  intro g coeff inner actual D word done scored factor exact
  obtain ⟨v,c⟩:=installed_sign ids p j i s rows x B u z w l
  change termValue word.result=inner.1 at v
  change word.gates=inner.2+_+_ at c
  have scale : (target:ℚ)=(termValue word.result:ℚ)*(val num:ℚ)*(val grid:ℚ)/(val den:ℚ):=by
    rw [exact,←scored.1,v]
    calc
      _=(inner.1:ℚ)*coeff*(val grid:ℚ):=by dsimp [coeff];ring
      _=_:=by rw [factor];ring
  obtain ⟨ok,work⟩:=common_grid out word.result num den grid hd target scale fits
  exact ⟨ok,Nat.add_le_add (c.le.trans (Nat.add_le_add_right (Nat.add_le_add_right scored.2 _) _)) work⟩

end MatchingPTAS.Resources.Serial
