import MatchingPTAS.WeightRouterUpdate

/-! Worst-case gate cost per original input, on each reachable prefix.
The construction itself uses the actual widths of individual numerals;
the common precision in the estimate is only a bound for the analysis. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset
variable {n b : ℕ}

set_option maxHeartbeats 1200000 in
theorem router_step_work (hb : 1<b) (hn : 0<n) (B : ℕ) (q : List (Record n)) (fit : ∀y∈q,recordBound B y)
    (x : Record n) (fitX : recordBound B x) (old : List (Key b)) (un : old.Nodup)
    (keys:old.toFinset=(shape (rules n b) q).keys) :
    let l:=shape (rules n b) q
    let T:=b*(b+Nat.log b n+1)
    let J:=B+b
    let addr:=B+2*b+2
    (serialUpdate b old l.maximum x).gates≤updateGates b (B+1) (indexBits n) T addr J := by
  intro l T J addr
  let m:=l.maximum
  let fresh:=serialMaximum m x
  let hits':=makeHitKeys b x
  let en:=serialEnabled n b fresh.result
  let oldKept:=gateFilter en old
  let sent:=gateFilter en hits'.result
  let born:=gateFilter (missing old) sent.result
  let data:=readUnits x sent.result
  have mPos : 0≤m:=max_nonneg q
  have a : rowBits x≤B+1:=(row_bits_le B x fitX).trans (Nat.le_succ _)
  have qeq : fresh.result=(shape (rules n b) (q++[x])).maximum:=by rw [shape_append];exact (serial_maximum m x mPos).1
  have maxWidth (ys : List (Record n)) (g:∀y∈ys,recordBound B y) : magnitudeBits (shape (rules n b) ys).maximum≤B+1:=by
    have p:=prefix_max_precision (b:=b) B ys g
    unfold magnitudeBits
    apply Nat.succ_le_of_lt (max_lt _ (Nat.log_lt_of_lt_pow (Nat.ne_of_gt (shape (rules n b) ys).maximum.den_pos) p.2))
    by_cases z:(shape (rules n b) ys).maximum.num.natAbs=0
    · simp [z]
    · exact Nat.log_lt_of_lt_pow z p.1
  have mq : magnitudeBits m≤B+1:=maxWidth q fit
  have eqs := (serial_maximum m x mPos).1
  have mx : magnitudeBits fresh.result≤B+1:=by
    rw [qeq];apply maxWidth
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact fit y h
    · exact List.mem_singleton.mp h ▸ fitX
  have cap : old.length≤T:=by rw [←List.toFinset_card_of_nodup un,keys];exact prefix_count hn hb q
  have ks:=make_hit_keys b hb x
  have src (k) (contains:k∈old ∨ k∈hits'.result) : k∈l.keys∪hits b x:=by
    rcases contains with h|h
    · exact mem_union_left _ (keys ▸ List.mem_toFinset.mpr h)
    · exact mem_union_right _ (ks.1 ▸ List.mem_toFinset.mpr h)
  have extents (k) (h:k∈old ∨ k∈hits'.result):=update_exponents hb q fit x fitX k (src k h)
  have width (k) (h:k∈old ∨ k∈hits'.result) : keyWidth k≤addr:=by
    exact Nat.succ_le_succ ((Nat.log_le_self _ _).trans (extents k h).2.2)
  have enable (k) (h:k∈old ∨ k∈hits'.result) : (en k).gates≤retireGates b (B+1) (indexBits n) J:=by
    have g:=(serial_enabled n b (by omega : 0<b) fresh.result (eqs ▸ mPos.trans (le_max_left ..)) k).2
    apply g.trans;unfold retireGates;dsimp only;gcongr <;> exact (extents k h).2.1
  have maxCost : fresh.gates≤maximumGates (B+1) (B+1):=by
    apply (serial_maximum m x mPos).2.trans;unfold maximumGates;gcongr
  have keyCost : hits'.gates≤classGates b (B+1)+b*offsetGates b (B+1):=by
    apply ks.2.2.trans;unfold classGates offsetGates offsetWidth;dsimp only;gcongr
  have prior : oldKept.gates≤T*retireGates b (B+1) (indexBits n) J:=
    (gate_filter en old _ (fun k hk=>enable k (.inl hk))).2.trans (Nat.mul_le_mul_right _ cap)
  have sendCost := (gate_filter en hits'.result _ (fun k hk=>enable k (.inr hk))).2.trans (Nat.mul_le_mul_right _ ks.2.1)
  have keep : sent.result=hits'.result.filter (fun k=>(en k).result):=(gate_filter en hits'.result _ (fun k hk=>enable k (.inr hk))).1
  have count : sent.result.length≤b:=keep ▸ (List.length_filter_le ..).trans ks.2.1
  have occurred (k) (h:k∈sent.result) : k∈hits'.result:=(List.mem_filter.mp (keep ▸ h)).1
  have absentCost (k) (h:k∈sent.result) : (missing old k).gates≤T*(3*b+3*addr+5)+1:=by
    have look:=(key_present k old addr (width k (.inr (occurred k h))) (fun l hl=>width l (.inl hl))).2.trans (Nat.mul_le_mul_right _ cap)
    exact Nat.succ_le_succ look
  have bornCost := (gate_filter (missing old) sent.result _ absentCost).2.trans (Nat.mul_le_mul_right _ count)
  have unitCost (k) (h:k∈sent.result) : roundGates b (rowBits x) (exponent k).natAbs≤roundGates b (B+1) J:=by
    have e:=(extents k (.inr (occurred k h))).1
    unfold roundGates;dsimp only;gcongr
  have rounded:=(read_units (by omega : 0<b) x sent.result _ unitCost).2.trans (Nat.mul_le_mul_right _ count)
  change fresh.gates+hits'.gates+oldKept.gates+sent.gates+born.gates+data.gates≤_
  unfold updateGates
  change sent.gates≤_ at sendCost
  change born.gates≤_ at bornCost
  change data.gates≤_ at rounded
  omega

end MatchingPTAS.WeightBlocks
