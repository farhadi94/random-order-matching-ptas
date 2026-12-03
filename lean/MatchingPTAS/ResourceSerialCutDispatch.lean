import MatchingPTAS.ResourceSerialAddressedScore
import MatchingPTAS.ResourceSerialStartupCost
import MatchingPTAS.CausalProgramExecution

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

theorem group_close_index {k} (g h:Fin k) (S i:ℕ) (p:ℚ) (t:ℕ→ℕ) (r:Request)
    (mem:(Window.close h i,r)∈groupPlan g S p t) : h=g ∧ i<S:=by
  simp only [groupPlan,List.mem_append,List.mem_singleton,List.mem_flatMap] at mem
  rcases mem with ((bad|⟨j,hj,hit⟩)|bad)
  · cases bad
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with bad|bad|bad|eq
    · cases bad
    · cases bad
    · cases bad
    · cases eq;exact ⟨rfl,List.mem_range.mp hj⟩
  · cases bad

theorem actual_close_index {O I W} {τ:ℚ} (a:ProgramRecipe O I W τ) (h:Fin a.K) (i:ℕ)
    (r:Request) (mem:(Window.close h i,r)∈a.schedule) : i<(a.spec h).stages:=by
  have somewhere:=(CausalCommandPlan.program_sublist I (priceSlots W τ) _ _ _).subset mem
  obtain ⟨g,_,hit⟩:=List.mem_flatMap.mp somewhere
  obtain ⟨eq,small⟩:=group_close_index g h _ i _ _ r hit
  subst g;exact small

def closeReadBill (k T Q L v:ℕ) :=k*((T*v+1)*(8*(T*v+1)*(Q*v^2+2+L*v)))

theorem close_read_poly (k T Q L:ℕ) : PolyCost (closeReadBill k T Q L):=by
  change PolyCost (fun x=>closeReadBill k T Q L x);simp only [closeReadBill];polycost

/-- Every public close operation indexes a filled calendar cell. Construct
a word for every possible (slot, stage) before the first input and drive
all vertices of a close phase from that one selected threshold. -/
theorem prepaid_closes {O I W n cap v out} {τ:ℚ} {a:ProgramRecipe O I W τ}
    (m:RegisterMachine a n cap out v) (T Q L:ℕ) (height:∀j,(a.spec j).stages≤T*v)
    (bits:out=Q*v^2+2+L*v) :
    let group:=(a.code (cap:=cap) m.units).group
    let S:=fun j:Fin a.K=>(a.spec (group j)).stages
    let read:=fun j i=>readPublic (S j) i (m.limit j)
    (∀j i r,(Window.close (group j) i,r)∈a.schedule→(read j i).result=m.limit j i) ∧
      (∑j:Fin a.K,∑i∈range (S j+1),(read j i).gates)≤closeReadBill a.K T Q L v:=by
  intro group S read
  constructor
  · intro j i r mem
    have early:=actual_close_index a (group j) i r mem
    rw [show (read j i).result=_ from (read_public (S j) i (m.limit j)).1,min_eq_left early.le]
  · have work j i : (read j i).gates≤8*(T*v+1)*out:=(read_public (S j) i (m.limit j)).2.trans
       (by gcongr;exact height (group j))
    have sum:=sum_stage_fee S (fun j i=>(read j i).gates) (T*v) (8*(T*v+1)*out) (fun j=>height (group j)) work
    simpa only [closeReadBill,←bits] using sum

end MatchingPTAS.Resources.Serial
