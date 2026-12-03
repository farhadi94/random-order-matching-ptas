import MatchingPTAS.ResourceSerialReplay
import MatchingPTAS.ResourceSerialRoute
import MatchingPTAS.ResourceSerialClock

/-! The permit test on each same-edge vote and the replay censor test are
evaluated from the current mask and the actual stored vertex labels. -/
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {n k v cap b : ℕ}

noncomputable def permitGate {O I W : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ) (ids : n≤2^v)
    (B C : ℕ) (row : Vertices n) (j : Fin a.K) (bits : Vector Bool a.K) (x : Record n) : WithGates Bool :=
  let early:=beforeGate (startSlot (priceSlots W τ) j).val bits
  let available:=gNot early.result
  let route:=classify ids row B C (a.toll j) x
  let eligible:=gAnd available.result route.result
  ⟨eligible.result,early.gates+available.gates+route.gates+eligible.gates⟩

theorem permit_gate {O I W B C : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ) (ids : n≤2^v)
    (unit : Record n→ℕ) (χ : Vector (Finset (Fin n)) a.B) (j : Fin a.K) (row : Vertices n)
    (same : row.rows.toFinset=χ[(a.cut (coords j).1).val]) (bits : Vector Bool a.K) (x : Record n)
    (fit : recordBound B x) (qn : (a.toll j).num.natAbs<2^C) (qd : (a.toll j).den<2^C) :
    (permitGate a ids B C row j bits x).result=(a.code (cap:=cap) unit).candidate χ j bits x ∧
    (permitGate a ids B C row j bits x).gates≤a.K+2*(n*(3*v))+(10*C+6)*(B+C)+4 := by
  obtain ⟨r,c⟩:=classify_route ids (fun (q : Fin a.K)=>a.cut (coords q).1) a.toll χ j row same B C x fit.1 fit.2 qn qd
  obtain ⟨e,bill⟩:=before_gate (startSlot (priceSlots W τ) j).val bits
  simp only [permitGate,e,r,gAnd,gNot,bill]
  exact ⟨rfl,by omega⟩

def survivesGate (ids : n≤2^v) (row : Vertices n) (x : Record n) : WithGates Bool :=
  let lo:=readVertex ids row x.edge.lo
  let hi:=readVertex ids row x.edge.hi
  let hit:=gOr lo.result hi.result
  let alive:=gNot hit.result
  ⟨alive.result,lo.gates+hi.gates+hit.gates+alive.gates⟩

theorem survives_gate (ids : n≤2^v) (row : Vertices n) (x : Record n) :
    (survivesGate ids row x).result=surviving row.rows.toFinset x ∧
    (survivesGate ids row x).gates≤2*(n*(3*v))+2 := by
  obtain ⟨a,ac⟩:=read_vertex ids row x.edge.lo
  obtain ⟨b,bc⟩:=read_vertex ids row x.edge.hi
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [survivesGate,gNot,gOr,Bool.not_eq_true',Bool.or_eq_false_iff,surviving,
      decide_eq_true_eq,List.mem_toFinset]
    simpa only [Bool.eq_false_iff] using and_congr (not_congr a) (not_congr b)
  · change _+_+1+1≤_;omega

theorem reference_filter (ids : n≤2^v) (row : Vertices n) (xs : List (Record n)) :
    let job:=markedRows (survivesGate ids row) xs [] 0
    job.result=xs.filter (surviving row.rows.toFinset) ∧ job.gates≤xs.length*(2*(n*(3*v))+2) := by
  intro job
  obtain ⟨a,h⟩:=marked_rows (survivesGate ids row) xs [] 0 (2*(n*(3*v))+2) (fun x _=>(survives_gate ids row x).2)
  simpa only [job,(survives_gate ids row _).1,List.reverse_nil,List.nil_append,Nat.zero_add] using And.intro a h

/-- Commit the current physical record to a slot after comparing its
maintained occupancy with cap. On overflow this marks the slot stopped. -/
def offerCell {A : Type} (u : ℕ) (fit : cap<2^u) (box : Box A cap) (x : A) : WithGates (Box A cap) :=
  match box with
  | .stopped=>⟨.stopped,0⟩
  | .live rows h=>
    let test:=below (fromNat u rows.length) (fromNat u cap)
    if accepted : test.result then
      have yes: rows.length<cap:=by
        have exactBit:=(below_spec (fromNat u rows.length) (fromNat u cap)).1
        change (below _ _).result=true at accepted
        rw [exactBit,fromNat_val _ _ (h.trans_lt fit),fromNat_val _ _ fit,decide_eq_true_eq] at accepted
        exact accepted
      ⟨.live (x::rows) (by simp;omega),test.gates⟩
    else ⟨.stopped,test.gates⟩

theorem offer_cell {A : Type} (u : ℕ) (fit : cap<2^u) (box : Box A cap) (x : A) :
    (offerCell u fit box x).result=box.offer x ∧ (offerCell u fit box x).gates≤6*u+1 := by
  cases box with
  | stopped=>simp [offerCell,Box.offer]
  | live rs r=>
    obtain ⟨e,c⟩:=below_spec (fromNat u rs.length) (fromNat u cap)
    rw [fromNat_val _ _ (r.trans_lt fit),fromNat_val _ _ fit] at e
    by_cases small:rs.length<cap <;> simp [offerCell,Box.offer,e,c,small]

def voteWrites {A : Type} (u : ℕ) (fit : cap<2^u) (boxes : Vector (Box A cap) k) (bits : Vector Bool k) (x : A) :=
  let atSlot:=fun j : Fin k=>if bits[j.val] then offerCell u fit boxes[j.val] x else ⟨boxes[j.val],0⟩
  (Vector.ofFn (fun j=>(atSlot j).result),∑j,(atSlot j).gates)

theorem vote_writes (u : ℕ) (fit : cap<2^u) (boxes : Vector (Box (Record n) cap) k)
    (bits : Vector Bool k) (x : Record n) :
    (voteWrites u fit boxes bits x).1=saveVotes boxes bits x ∧
    (voteWrites u fit boxes bits x).2≤k*(6*u+1) := by
  constructor
  · apply Vector.ext;intro i hi
    simp only [voteWrites,saveVotes,Vector.getElem_ofFn]
    cases bits[i] <;> simp [(offer_cell u fit _ _).1]
  · unfold voteWrites
    apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin k=>6*u+1) ?_).trans_eq (by simp)
    intro j _;dsimp only;split
    · exact (offer_cell u fit _ _).2
    · exact Nat.zero_le _

end MatchingPTAS.Resources.Serial
