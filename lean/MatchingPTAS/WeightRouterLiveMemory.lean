import MatchingPTAS.WeightRouterScratch
import MatchingPTAS.WeightRouterWorkspace
import MatchingPTAS.WeightRouterPowerSchedule

/-! All intermediate key lists have a fixed-width representation on each
reachable update, even when the new maximum retires every former key.
The largest arithmetic word is bounded independently of the current
stream position. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset
variable {n b : ℕ}

private theorem filter_sublist {α : Type} (φ : α→WithGates Bool) (xs:List α) :
    (gateFilter φ xs).result.Sublist xs := by
  induction xs with
  | nil=>exact .slnil
  | cons a xs ih=>
    change (if (φ a).result then a::(gateFilter φ xs).result else (gateFilter φ xs).result).Sublist (a::xs)
    split <;> first | exact List.Sublist.cons₂ _ ih | exact List.Sublist.cons _ ih

theorem narrowed_sublist (B t:ℕ) (xs ys:List (Key b))
    (sub:ys.Sublist xs) (witness:∃line:keyRows b B t,line.val.map Subtype.val=xs) :
    ∃line:keyRows b B t,line.val.map Subtype.val=ys := by
  obtain ⟨line,h⟩:=witness
  have len:xs.length≤t:=((List.length_map (as:=line.val) _).symm.trans (congrArg List.length h)) ▸ line.property
  apply narrow_key_list B t ys (sub.length_le.trans len)
  intro k hk
  have on:k∈line.val.map Subtype.val:=h ▸ sub.subset hk
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp on
  exact j.property

theorem complete_work_lists (hb:1<b) (hn:0<n) (B:ℕ) (q:List (Record n)) (fit:∀y∈q,recordBound B y)
    (x:Record n) (fitX:recordBound B x) (old:List (Key b)) (once:old.Nodup) (keys:old.toFinset=(shape (rules n b) q).keys) :
    let T:=b*(b+Nat.log b n+1)
    let m:=(shape (rules n b) q).maximum
    let h:=(makeHitKeys b x).result
    let enabled:=serialEnabled n b (serialMaximum m x).result
    let k:=(gateFilter enabled old).result
    let s:=(gateFilter enabled h).result
    let a:=(gateFilter (missing old) s).result
    let d:=(serialUpdate b old m x).result
    (∃line:keyRows b B T,line.val.map Subtype.val=old) ∧
    (∃line:keyRows b B b,line.val.map Subtype.val=h) ∧
    (∃line:keyRows b B T,line.val.map Subtype.val=k) ∧
    (∃line:keyRows b B b,line.val.map Subtype.val=s) ∧
    (∃line:keyRows b B b,line.val.map Subtype.val=a) ∧
    (∃line:keyRows b B T,line.val.map Subtype.val=d.keys) ∧
      ∃line:reportedRows b B b,line.val.map (fun p=>(p.1.val,p.2.val))=d.forwarded := by
  intro T m h enabled k s a d
  obtain ⟨orig,found,new,report⟩:=update_scratch_rows hb hn B q fit x fitX old once keys
  have pending:=narrowed_sublist B b h s (filter_sublist enabled h) found
  exact ⟨orig,found,narrowed_sublist B T old k (filter_sublist enabled old) orig,pending,
    narrowed_sublist B b s a (filter_sublist (missing old) s) pending,new,report⟩

def routingTableBits (b B n : ℕ) :=
  let T:=b*(b+Nat.log b n+1)
  (slotBits B b+1)*(3*T+3*b)+(slotBits B b+b^b+1)*b

theorem tables_and_registers (b B n : ℕ) :
    routingTableBits b B n + 16*arithmeticWidth b B (indexBits n)+16 ≤
    (512*(b+1)^3+4*(b+1)*(b^b+1))*(B+1)*(indexBits n+Nat.log b n+1) := by
  apply (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (register_bound B b (indexBits n))) _) 16).trans
  simp only [routingTableBits,slotBits]
  generalize b^b=u
  generalize indexBits n=v
  generalize Nat.log b n=l
  ring_nf
  omega

end MatchingPTAS.WeightBlocks
