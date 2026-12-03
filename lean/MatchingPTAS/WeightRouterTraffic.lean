import MatchingPTAS.WeightRouterTables
import MatchingPTAS.WeightRouterLiveMemory

/-! Table traffic charged separately from the arithmetic gates. The
linear searches may be performed by scanning their entire input tables,
also if a key was found early. Payloads in the state directory are
indices into the bounded-copy store. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset
variable {b n : ℕ}

def tableAccesses (old : List (Key b)) (m : ℚ) (x : Record n) :=
  let h:=(makeHitKeys b x).result
  let enabled:=serialEnabled n b (serialMaximum m x).result
  let kept:=(gateFilter enabled old).result
  let sent:=(gateFilter enabled h).result
  let born:=(gateFilter (missing old) sent).result
  let u:=(serialUpdate b old m x).result
  -- Generate, filter, append and store the key and receipt lists.
  let build:=old.length+h.length+kept.length+sent.length+
    (sent.length*(old.length+1)+born.length)+(kept.length+born.length+u.keys.length)+
    (sent.length+u.forwarded.length)
  -- Per surviving key, scan the old directory and the receipt list.
  let deliver:=u.keys.length*(old.length+u.forwarded.length+3)
  2*(build+deliver)

def rowTransferBits (B b n:ℕ) :=
  slotBits B b+(b^b+1)+indexBits (b*(b+Nat.log b n+1))+3

theorem traffic_at_arrival (hb:1<b) (hn:0<n) (B:ℕ) (q:List (Record n)) (fit:∀y∈q,recordBound B y)
    (x:Record n) (fitX:recordBound B x) (old:List (Key b)) (un:old.Nodup) (keys:old.toFinset=(shape (rules n b) q).keys) :
    let T:=b*(b+Nat.log b n+1)
    tableAccesses old (shape (rules n b) q).maximum x * rowTransferBits B b n ≤
      32*(T+b+1)^2*rowTransferBits B b n := by
  intro T
  let m:=(shape (rules n b) q).maximum
  let h:=(makeHitKeys b x).result
  let en:=serialEnabled n b (serialMaximum m x).result
  let kept:=(gateFilter en old).result
  let sent:=(gateFilter en h).result
  let born:=(gateFilter (missing old) sent).result
  let u:=(serialUpdate b old m x).result
  have lists:=complete_work_lists hb hn B q fit x fitX old un keys
  have len {ℓ : ℕ} {ks : List (Key b)} (z : ∃r:keyRows b B ℓ,r.val.map Subtype.val=ks) : ks.length≤ℓ:=by
    obtain ⟨r,eq⟩:=z
    exact ((List.length_map (as:=r.val) _).symm.trans (congrArg List.length eq)) ▸ r.property
  obtain ⟨a,c,d,e,f,g,_⟩:=lists
  have A:old.length≤T:=len a
  have C:h.length≤b:=len c
  have D:kept.length≤T:=len d
  have E:sent.length≤b:=len e
  have F:born.length≤b:=len f
  have G:u.keys.length≤T:=len g
  have H:u.forwarded.length≤b:=(update_spec hb old un m (max_nonneg q) x).2.2.2.2
  have EH:sent.length*(old.length+1)≤b*(T+1):=Nat.mul_le_mul E (Nat.add_le_add_right A 1)
  have GA:u.keys.length*(old.length+u.forwarded.length+3)≤T*(T+b+3):=
    Nat.mul_le_mul G (Nat.add_le_add_right (Nat.add_le_add A H) 3)
  apply Nat.mul_le_mul_right
  change 2*(old.length+h.length+kept.length+sent.length+(sent.length*(old.length+1)+born.length)+
    (kept.length+born.length+u.keys.length)+(sent.length+u.forwarded.length)+u.keys.length*(old.length+u.forwarded.length+3))≤_
  calc
    _ ≤ 2*(T+b+T+b+(b*(T+1)+b)+(T+b+T)+(b+b)+T*(T+b+3)) := by omega
    _ ≤ _ := by ring_nf;omega

end MatchingPTAS.WeightBlocks
