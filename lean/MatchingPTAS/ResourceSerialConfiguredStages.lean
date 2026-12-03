import MatchingPTAS.ResourceSerialStageInit
import MatchingPTAS.ResourceSerialMenuTime
import MatchingPTAS.CausalGeometryConstants

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

def countBill (w:ℕ) := w*(10*(w+w))+(w*(6*(w+1))+6*w+9*(w+1))+
    (w+1)*(6*(w+1))+5*(w+1)+(w+1)*(10*((w+1)+(w+1)))

/-- Generate all actual numbers of windows from n, including the zero
height of every outer mark-only slot. A finite table of literals
and the one-parameter work/space polynomial precede the graph. -/
theorem configured_stage_counts {W} {τ : ℚ} (t:TuningInput W τ) (I H:ℕ) :
    let k:=(t.program I 0 scoreDen).K
    let design:=fun j:Fin k=>(t.innerAt I (coords j).1 ((coords j).2.1.val-1)).design
    ∃C:Fin k→ℕ,∃p:Fin k→PositiveRatio,∃P:Polynomial ℕ,∀n v,0<n→0<v→n≤2^v→
      (∀j,((t.program I n scoreDen).spec j).stages≤H*v)→
      let job:=fun j:Fin k=>let w:=C j*v
        if (coords j).2.1.val=0 then WithGates.mk (zero (w+1)) 0 else
          stageCount (fromNat w n) (fromNat w (p j).top) (fromNat w (p j).bot) (fromNat w (design j).k)
      (∀j,val (job j).result=((t.program I n scoreDen).spec j).stages) ∧
        (∑j:Fin k,((job j).gates+(C j*v+1)))≤P.eval v:=by
  intro k design
  let C:=fun j:Fin k=>Classical.choose (compiled_stages (design j) H)
  let p:=fun j:Fin k=> Classical.choose (Classical.choose_spec (compiled_stages (design j) H))
  have widths j:=Classical.choose_spec (Classical.choose_spec (compiled_stages (design j) H))
  let f:=fun (j:Fin k) (v:ℕ)=>countBill (C j*v)+(C j*v+1)
  obtain ⟨P,cost⟩:=PolyCost.finite univ f (fun j _=>by
    change PolyCost (fun x=>countBill (C j*x)+(C j*x+1));unfold countBill;polycost)
  refine ⟨C,p,P,?_⟩;intro n v hn hv room stages job
  have spec (j:Fin k) : ((t.program I n scoreDen).spec j).stages=
    if (coords j).2.1.val=0 then 0 else (design j).stages n:=by
    change ((if (coords j).2.1.val=0 then _ else _) : Geometry).stages=_;split <;> rfl
  have word (j:Fin k) : val (job j).result=((t.program I n scoreDen).spec j).stages ∧
      (job j).gates≤countBill (C j*v):=by
    rw [spec]
    by_cases mark:(coords j).2.1.val=0
    · simp only [job,if_pos mark,val_zero,le_refl,Nat.zero_le,true_and]
    · have st:(design j).stages n≤H*v:=by simpa only [spec,if_neg mark] using stages j
      have z:=widths j n v hn hv room st
      simpa only [job,if_neg mark,C,p,countBill] using z
  exact ⟨fun j=>(word j).1,(sum_le_sum (s:=univ) (fun j _=>Nat.add_le_add_right (word j).2 _)).trans (cost v)⟩

end MatchingPTAS.Resources.Serial
