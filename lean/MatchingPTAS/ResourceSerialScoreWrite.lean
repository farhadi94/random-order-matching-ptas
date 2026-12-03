import MatchingPTAS.ResourceSerialConfiguredBill
import MatchingPTAS.ResourceSerialRegister
import MatchingPTAS.ResourceGridControl

namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap v : ℕ} {τ : ℚ}

noncomputable def scoreWord {out q} (ids : n≤2^v) (p : ProgramRecipe O I W τ)
    (B u z w l : ℕ) (one : Word out) (num den : Word q)
    (s : Frame n p.K cap p.B) (j : Fin p.K) (i : ℕ) (rows : List (Record n)) (x : Fin n) :=
  let signed:=installedSign ids p j i s rows x B u z w l
  let scale:=commonGrid out signed.result num den one
  WithGates.mk scale.result (signed.gates+scale.gates)

theorem score_write {out q} (ids : n≤2^v) (p : ProgramRecipe O I W τ)
    (B u z w l H : ℕ) (menu : WidthMenu p n cap v B u z w l H) (one : Word out) (num den : Word q)
    (G : GraphInput n) (ints : WeightBlocks.IntegerInput G W) (s : Frame n p.K cap p.B)
    (valid : AllRows (GoodLabel G B) s) (j : Fin p.K) (i : ℕ) (rows : List (Record n)) (x : Fin n)
    (fit : rows.length≤cap) (readable : ∀a∈rows,recordBound B a)
    (A : ℕ) (room:A<2^out) (positive:0<val one) (denPos:0<val den) :
    let g:=installedKernel p j i
    let actual:=(p.code (cap:=cap) inputUnits).score s.colors s.censors s.boxes j i rows x
    let result:=scoreWord ids p B u z w l one num den s j i rows x
    OnGrid (val one) A actual →
    g.increment/(g.common:ℚ)/g.candidate=(val num:ℚ)/(val den:ℚ) →
    loadValue (val one) result.result=actual ∧
    result.gates≤H+
       (q*(10*(w+g.support+2+q))+out*(10*(w+g.support+2+q+out))+(w+g.support+2+q+out)*(6*(q+1))) := by
  intro g actual result on factor
  obtain ⟨target,targetEq,small⟩:=on
  obtain ⟨poly,con,sf,nf,nc,oc,sc,wb,gb,capFit,lo,hi,prec,bill⟩:=menu.ok j i
  have inner:=installed_bits ids p j i s rows x B u z w l (menu.poly j i) G ints
    (actual_retained G B s valid) fit readable (fun j e he=>((valid j).1 e he).2)
    poly con sf nf nc oc sc wb gb capFit lo hi prec
  have dy : (target:ℚ)=actual*(val one:ℚ):=by rw [targetEq];field_simp [Nat.ne_of_gt positive]
  obtain ⟨value,cost⟩:=installed_grid ids p j i s rows x B u z w l out num den one denPos target
    (small.trans_lt room) _ inner factor dy
  constructor
  · change ((termValue _ : ℤ):ℚ)/(val one:ℚ)=actual
    rw [show termValue result.result=target from value];exact targetEq.symm
  · exact cost.trans (Nat.add_le_add_right bill _)

end MatchingPTAS.Resources.Serial
