import MatchingPTAS.ResourceSerialConfiguredStages
import MatchingPTAS.ResourceSerialSetupSpace

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

/-- Uniform preprocessing receipt. The same compilation produces the
exact physical command counts and the table image billed below. For a
fixed layout the polynomial is chosen before every input, confidence
setting, guessed horizon, and retry limit. The complete sum of all
input-dependent initialization gates can be retained while the public
tables remain resident. -/
theorem configured_setup {W} {τ : ℚ} (t:TuningInput W τ) (I s M T H c Q L R:ℕ) :
    let k:=(t.program I 0 scoreDen).K
    let design:=fun j:Fin k=>(t.innerAt I (coords j).1 ((coords j).2.1.val-1)).design
    ∃C:Fin k→ℕ,∃p:Fin k→PositiveRatio,∃P:Polynomial ℕ,∀n v,0<n→0<v→n≤2^v→
      let a:=t.program I n scoreDen
      (∀j,(a.spec j).stages≤T*v)→
      let count:=fun j:Fin k=>let w:=C j*v
        if (coords j).2.1.val=0 then WithGates.mk (zero (w+1)) 0 else
          stageCount (fromNat w n) (fromNat w (p j).top) (fromNat w (p j).bot) (fromNat w (design j).k)
      let S:=max T H*v;let u:=wordBits (T*v+1);let r:=R*v^2+1;let o:=Q*v^2+2+L*v
      let q:=(2*(s+s*(H+1)*M+1)+c+1)*v;let d:=(2*(s+s*(T+1)*M+1)+1)*v
      let z:=univ.sup C*v+1
      (∀j,val (count j).result=(a.spec j).stages) ∧
      (∑j:Fin k,((count j).gates+(C j*v+1)))+
        (publicImageBits k S u r o q d z+publicWork k s M T H c Q L v)≤P.eval v:=by
  intro k design
  obtain ⟨C,p,Pc,compute⟩:=configured_stage_counts t I T
  obtain ⟨Pi,image⟩:=setup_image_bound k s M T H c Q L R (univ.sup C)
  refine ⟨C,p,Pc+Pi,?_⟩;intro n v hn hv digits a stages count S u r o q d z
  obtain ⟨eqc,work⟩:=compute n v hn hv digits stages
  exact ⟨eqc,(Nat.add_le_add work (image v)).trans_eq (Polynomial.eval_add ..).symm⟩

end MatchingPTAS.Resources.Serial
