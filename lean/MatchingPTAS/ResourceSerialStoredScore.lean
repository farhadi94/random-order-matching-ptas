import MatchingPTAS.ResourceSerialScoreWrite
import MatchingPTAS.ResourceSerialFrameWrite

namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap v : ℕ} {τ : ℚ}

noncomputable def storedScore {out q} (ids : n≤2^v) (p : ProgramRecipe O I W τ)
    (B u z w l : ℕ) (one : Word out) (ratio : Fin p.K→ℕ→Word q×Word q)
    (s : StoredFrame n p.K cap p.B out) (j : Fin p.K) (i : ℕ) (rows : List (Record n)) (x : Fin n) :=
  scoreWord ids p B u z w l one (ratio j i).1 (ratio j i).2 (s.denote (val one)) j i rows x

def gridCost (D w q out : ℕ) :=
  q*(10*(w+D+2+q))+out*(10*(w+D+2+q+out))+(w+D+2+q+out)*(6*(q+1))

/-- This is the live-reference 'scores' field used by the register machine.
The proof derives row precision from the actually occupied frame slot. -/
theorem stored_score {out q} (ids : n≤2^v) (p : ProgramRecipe O I W τ)
    (B u z w l H : ℕ) (menu : WidthMenu p n cap v B u z w l H) (one : Word out)
    (ratio : Fin p.K→ℕ→Word q×Word q) (A S : ℕ) (room:A<2^out) (positive:0<val one)
    (scale : ∀j i,let g:=installedKernel p j i;let c:=ratio j i
      0<val c.2 ∧ g.increment/(g.common:ℚ)/g.candidate=(val c.1:ℚ)/(val c.2:ℚ))
    (G : GraphInput n) (ints : WeightBlocks.IntegerInput G W) :
    ∀s : StoredFrame n p.K cap p.B out,AllRows (GoodLabel G B) (s.denote (val one))→
    ∀g i,Permitted (p.code (n:=n) (cap:=cap) inputUnits) (val one) A S (.candidates g i)→∀j : Fin p.K,
    (p.code (n:=n) (cap:=cap) inputUnits).group j=g→∀prior xs h,s.slots[j.val]=.reference prior (.live xs h)→∀x : Fin n,
    let real:=storedScore ids p B u z w l one ratio s j i xs x
    loadValue (val one) real.result=(p.code inputUnits).score (s.denote (val one)).colors
       (s.denote (val one)).censors s.boxes j i xs x ∧
    real.gates≤H+Finset.univ.sup (fun k : Fin p.K=>gridCost (installedKernel p k 0).support w q out) := by
  intro s valid g i permitted j group prior xs h live x
  let f:=s.denote (val one)
  have buffer:= (valid j).2
  change ∀r∈(fields (s.slots.map (StoredSlot.denote (val one)))[j.val]).buf.rows,GoodLabel G B r at buffer
  simp only [Vector.getElem_map,live,StoredSlot.denote,fields,Box.rows] at buffer
  have source:∀r∈xs,recordBound B r:=fun r hr=>(buffer r hr).2
  have chosen:=scale j i
  have on:=permitted j group f xs h x
  obtain ⟨value,fee⟩:=score_write ids p B u z w l H menu one (ratio j i).1 (ratio j i).2 G ints f valid j i xs x h source
    A room positive chosen.1 on chosen.2
  have bound:gridCost (installedKernel p j i).support w q out≤Finset.univ.sup (fun k : Fin p.K=>gridCost (installedKernel p k 0).support w q out):=
    Finset.le_sup (f:=fun k : Fin p.K=>gridCost (installedKernel p k 0).support w q out) (Finset.mem_univ j)
  exact ⟨value,fee.trans (Nat.add_le_add_left bound _)⟩

end MatchingPTAS.Resources.Serial
