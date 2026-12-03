import MatchingPTAS.WeightHorizonIndex
import MatchingPTAS.WeightHorizonStartupCost

/-! Generate the horizon table and select its entry with polynomially many gates in the public logarithmic parameter. -/
namespace MatchingPTAS.UnknownLength
open Resources Resources.Serial WeightBlocks LengthGrid

private def selectorConstant (A D : ℕ) :=
  let F:=2*D+8
  let G:=D+2
  A+6*F+D*(6*F+4*G)+(D+2)*(F+G+1)+F+G

private theorem selector_budget (A D e x j w : ℕ) (pos : 0<x) (jobs : j≤D*x) (word : w≤(2*D+8)*x) :
    let v:=indexBits j
    let C:=selectorConstant A D
    j≤C*x ∧ w≤C*x ∧ v≤C*x ∧ A*x^e+(6*w+j*(6*w+4*v))+(j+2)*(w+v+1)≤C*x^(e+2) := by
  intro v C
  let F:=2*D+8
  let G:=D+2
  have idx : v≤G*x:=by
    have log:=Nat.log_le_self 2 j
    change Nat.log 2 j+1≤(D+2)*x
    nlinarith only [log,jobs,pos]
  have span : D≤C ∧ F≤C ∧ G≤C:=by dsimp only [C,selectorConstant,F,G];omega
  refine ⟨jobs.trans (Nat.mul_le_mul_right _ span.1),word.trans (Nat.mul_le_mul_right _ span.2.1),
    idx.trans (Nat.mul_le_mul_right _ span.2.2),?_⟩
  have j2 : j+2≤(D+2)*x:=by nlinarith only [jobs,pos]
  have view : w+v+1≤(F+G+1)*x:=by change w≤F*x at word;nlinarith only [word,idx,pos]
  have s1 : 6*w+j*(6*w+4*v)≤6*(F*x)+(D*x)*(6*(F*x)+4*(G*x)):=by gcongr
  have s2:=Nat.mul_le_mul j2 view
  have base : x≤x^(e+2):=by simpa only [pow_one] using Nat.pow_le_pow_right pos (by omega : 1≤e+2)
  have quad:=Nat.pow_le_pow_right pos (by omega : 2≤e+2)
  have exp:=Nat.pow_le_pow_right pos (by omega : e≤e+2)
  have a:=Nat.mul_le_mul_left A exp
  have aa:=Nat.mul_le_mul_left (6*F) base
  have k:=Nat.mul_le_mul_left (D*(6*F+4*G)+(D+2)*(F+G+1)) quad
  change _≤(A+6*F+D*(6*F+4*G)+(D+2)*(F+G+1)+F+G)*x^(e+2)
  nlinarith only [s1,s2,a,aa,k,Nat.zero_le (F*x^(e+2)),Nat.zero_le (G*x^(e+2))]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1400000 in
theorem prepared_horizon_selector (b : ℕ) (hb : 1<b) :
    let d:=b*b^b
    let f:=1+(1/(b:ℝ))/((b^b:ℕ):ℝ)
    ∃D C E : ℕ,∀n h : ℕ,0<n →
      let Λ:=logBudget n h
      let w:=D*Λ+D+3*Λ+3
      let j:=bankSize n f
      let v:=indexBits j
      let grid:=fun i=>computeHorizon w (fromNat (d+2) d) i
      let get:=fun i=>(grid i).result
      j≤C*Λ ∧ w≤C*Λ ∧ v≤C*Λ ∧
      ∀hf : 1<f,∀m : ℕ,m≤n*n →
        let p:=horizonIndex (fromNat w m) get j v
        val p.result=(selectedIndex n f hf m).val ∧
        (∑i:Fin j,(grid i.val).gates)+p.gates+(j+2)*(w+v+1)≤C*Λ^E := by
  intro d f
  obtain ⟨D,A,e,gridCost⟩:=horizon_startup_words b hb
  refine ⟨D,selectorConstant A D,e+2,?_⟩
  intro n h hn Λ w j v grid get
  obtain ⟨_,countRoom,_,jobs,word,correct,paid⟩:=gridCost n h hn
  obtain ⟨jbound,wbound,vbound,budget⟩:=selector_budget A D e Λ j w (Nat.succ_pos _) jobs word
  refine ⟨jbound,wbound,vbound,?_⟩
  intro hf m limited p
  have value : val (fromNat w m)=m:=fromNat_val w m (limited.trans_lt countRoom)
  have ids : j≤2^v:=(Nat.lt_pow_succ_log_self (by decide : 1<2) j).le
  have fields (i) (hi:i<j):val (get i)=lengthAt f i:=correct ⟨i,hi⟩
  have scan:=horizon_index (v:=v) n f hf (fromNat w m) (value.le.trans limited) get fields ids
  refine ⟨scan.1.trans (congrArg (fun a=>(selectedIndex n f hf a).val) value),?_⟩
  have generation : (∑i:Fin j,(grid i.val).gates)≤A*Λ^e:=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans paid)
  exact (Nat.add_le_add_right (Nat.add_le_add generation scan.2) _).trans budget

end MatchingPTAS.UnknownLength
