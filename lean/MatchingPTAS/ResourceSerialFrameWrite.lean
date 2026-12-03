import MatchingPTAS.ResourceSerialSlotWrite
import MatchingPTAS.ResourceSerialMarker

/-! Gate evaluation of a physical arrival after the same-record vote scan.
Encoded colors, censors and training registers are preserved between arrivals. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {n k cap b w v : ℕ}

structure StoredFrame (n k cap b w : ℕ) where
  colors : Vector (Vertices n) b
  censors : Vector (Vertices n) k
  boxes : Vector (Box (Record n) cap) k
  policies : Vector (Option (Departure n)) k
  slots : Vector (StoredSlot n cap w) k

def StoredFrame.denote (D : ℕ) (s : StoredFrame n k cap b w) : Frame n k cap b :=
  ⟨s.colors.map (fun r=>r.rows.toFinset),s.censors.map (fun r=>r.rows.toFinset),s.boxes,s.policies,
    s.slots.map (StoredSlot.denote D)⟩

def groupWrite {A : Type} (group : Fin k→Fin k) (g : Fin k) (z : Vector A k)
    (f : Fin k→A→WithGates A) : WithGates (Vector A k) :=
  let item:=fun j=>if group j=g then f j z[j.val] else ⟨z[j.val],0⟩
  ⟨Vector.ofFn (fun j=>(item j).result),∑j,(item j).gates⟩

theorem group_write {A L : Type} (code : CopyCode n k cap b) (g : Fin k) (z : Vector A k)
    (f : Fin k→A→WithGates A) (d : A→L) (model : Fin k→L→L) (H : ℕ)
    (refine : ∀j : Fin k,d (f j z[j.val]).result=model j (d z[j.val]))
    (work : ∀j : Fin k,(f j z[j.val]).gates≤H) :
    (groupWrite code.group g z f).result.map d=groupMap code g (z.map d) model ∧
    (groupWrite code.group g z f).gates≤k*H := by
  constructor
  · apply Vector.ext;intro i hi
    let j : Fin k:=⟨i,hi⟩
    simp only [groupWrite,groupMap,Vector.getElem_map,Vector.getElem_ofFn]
    by_cases eq:code.group j=g
    · simpa [eq,j] using refine j
    · simp [eq,j]
  · unfold groupWrite
    apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin k=>H) ?_).trans_eq (by simp)
    intro j _;dsimp only;split
    · exact work j
    · exact Nat.zero_le _

theorem active_group_write {A L : Type} (code : CopyCode n k cap b) (g : Fin k) (z : Vector A k)
    (f : Fin k→A→WithGates A) (d : A→L) (model : Fin k→L→L) (H : ℕ)
    (ok : ∀j : Fin k,code.group j=g→d (f j z[j.val]).result=model j (d z[j.val]))
    (paid : ∀j : Fin k,code.group j=g→(f j z[j.val]).gates≤H) :
    (groupWrite code.group g z f).result.map d=groupMap code g (z.map d) model ∧
    (groupWrite code.group g z f).gates≤k*H := by
  constructor
  · apply Vector.ext;intro i hi
    let j : Fin k:=⟨i,hi⟩
    simp only [groupWrite,groupMap,Vector.getElem_map,Vector.getElem_ofFn]
    by_cases eq:code.group j=g
    · simpa [eq,j] using ok j eq
    · simp [eq,j]
  · unfold groupWrite
    apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin k=>H) ?_).trans_eq (by simp)
    intro j _;dsimp only;split
    · next h=>exact paid j h
    · exact Nat.zero_le _

def gatedSlot (pred : WithGates Bool) (ids : n≤2^v) (u : ℕ) (capFit : cap<2^u) (one : Word w)
    (x : Record n) (s : StoredSlot n cap w) : WithGates (StoredSlot n cap w) :=
  let write:=storedArrival ids u capFit one pred.result x s
  ⟨write.result,pred.gates+write.gates⟩

def physicalWrite {O I W : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B C u : ℕ)
    (capFit : cap<2^u) (one : Word w) (unit : Record n→ℕ)
    (win : Option (Window a.K)) (s : StoredFrame n a.K cap a.B w) (mask : Vector Bool a.K) (x : Record n) :
    WithGates (StoredFrame n a.K cap a.B w) :=
  let code:=a.code (cap:=cap) unit
  let write:=voteWrites u capFit s.boxes mask x
  let base:={s with boxes:=write.1}
  let train:=fun g (test : Fin a.K→WithGates Bool) =>
    let copy:=groupWrite code.group g s.slots (fun j old=>gatedSlot (test j) ids u capFit one x old)
    WithGates.mk {base with slots:=copy.result} (write.2+copy.gates)
  match win with
  | some (.mark g)=>
    let ref:=beforeGate g.val mask
    if ref.result then
      let mark:=putEnds ids x s.censors[g.val]
      ⟨{base with censors:=s.censors.set g.val mark.result},write.2+ref.gates+mark.gates⟩
    else ⟨base,write.2+ref.gates⟩
  | some (.reference g _)=>train g (fun _=>
    let ref:=beforeGate g.val mask
    let live:=survivesGate ids s.censors[g.val] x
    let ok:=gAnd ref.result live.result
    ⟨ok.result,ref.gates+live.gates+ok.gates⟩)
  | some (.candidates g _) | some (.degrees g _)=>train g (fun j=>
    permitGate a ids B C s.colors[(a.cut (coords j).1).val] j mask x)
  | _=>⟨base,write.2⟩

def commitCost (n k v B C w u : ℕ) :=
  k*(6*u+1)+k+2*(n*(3*v))+k*(k+2*(n*(3*v))+(10*C+6)*(B+C)+4+endpointWork n v w u)

/-- The archive writes and active phase update are on exactly the previously
sampled same-record mask. -/
theorem physical_write {O I W : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B C u : ℕ)
    (capFit : cap<2^u) (one : Word w) (pos : 0<val one) (unit : Record n→ℕ)
    (win : Option (Window a.K)) (s : StoredFrame n a.K cap a.B w) (mask : Vector Bool a.K) (x : Record n)
    (fit : recordBound B x) (room : ∀j : Fin a.K,storedOk one x.edge s.slots[j.val])
    (thresholds : ∀j,(a.toll j).num.natAbs<2^C ∧ (a.toll j).den<2^C) :
    let code:=a.code (cap:=cap) unit
    let job:=physicalWrite a ids B C u capFit one unit win s mask x
    job.result.denote (val one)=applyPhysical code win (s.denote (val one)) mask x ∧
      job.gates≤commitCost n a.K v B C w u := by
  intro code job
  let upper:=a.K+2*(n*(3*v))+(10*C+6)*(B+C)+4
  obtain ⟨saved,storeCost⟩:=vote_writes u capFit s.boxes mask x
  let d:=StoredSlot.denote (n:=n) (cap:=cap) (w:=w) (val one)
  have group (g : Fin a.K) (test : Fin a.K→WithGates Bool) (bits : Fin a.K→Bool)
      (testEq : ∀j,(test j).result=bits j) (paid : ∀j,(test j).gates≤upper) :=
    group_write code g s.slots (fun j s=>gatedSlot (test j) ids u capFit one x s) d
      (fun j st=>onArrival st (bits j) x) (upper+endpointWork n v w u)
      (fun j=>((stored_arrival ids u capFit one pos (test j).result x s.slots[j.val] (room j)).1).trans
        (by rw [testEq j])) (fun j=>Nat.add_le_add (paid j) (stored_arrival ids u capFit one pos _ x _ (room j)).2)
  have plain : (voteWrites u capFit s.boxes mask x).2≤commitCost n a.K v B C w u :=
    storeCost.trans (by dsimp [commitCost];omega)
  have groupCost (z : ℕ) (hz:z≤a.K*(upper+endpointWork n v w u)) :
      (voteWrites u capFit s.boxes mask x).2+z≤commitCost n a.K v B C w u :=
    (Nat.add_le_add storeCost hz).trans (by dsimp [upper,commitCost];omega)
  have sameRef (g : Fin a.K) : code.ref g mask x=beforeHit g.val mask:=rfl
  have permit (j : Fin a.K) :=permit_gate (cap:=cap) a ids unit (s.denote (val one)).colors j
    s.colors[(a.cut (coords j).1).val] (by simp [StoredFrame.denote]) mask x fit (thresholds j).1 (thresholds j).2
  cases win with
  | none=>exact ⟨by simp [job,physicalWrite,applyPhysical,StoredFrame.denote,saved],plain⟩
  | some cmd=>
    cases cmd with
    | mark g=>
      obtain ⟨ref,rc⟩:=before_gate g.val mask
      obtain ⟨endpoints,ec⟩:=put_ends ids x s.censors[g.val]
      by_cases hit:beforeHit g.val mask=true
      · simp only [job,physicalWrite,ref,hit,if_true,applyPhysical,sameRef,StoredFrame.denote,Vector.map_set,
          Vector.getElem_map,saved,endpoints]
        exact ⟨trivial,by dsimp [commitCost];omega⟩
      · simp only [job,physicalWrite,ref,hit,applyPhysical,sameRef,StoredFrame.denote,saved]
        exact ⟨rfl,by dsimp [commitCost];omega⟩
    | reference g i=>
      let test (_ : Fin a.K) : WithGates Bool:=
        let t:=beforeGate g.val mask;let y:=survivesGate ids s.censors[g.val] x
        ⟨(gAnd t.result y.result).result,t.gates+y.gates+1⟩
      obtain ⟨r,rc⟩:=before_gate g.val mask
      obtain ⟨z,zc⟩:=survives_gate ids s.censors[g.val] x
      have grp:=group g test (fun _=>code.ref g mask x && surviving (s.denote (val one)).censors[g.val] x)
        (fun j=>by simp [test,gAnd,r,z,sameRef,StoredFrame.denote])
        (fun j=>by dsimp [test,upper];omega)
      exact ⟨by
        simp only [job,physicalWrite,applyPhysical,StoredFrame.denote,saved]
        exact congrArg (fun slots=>Frame.mk _ _ _ _ slots) grp.1,groupCost _ grp.2⟩
    | candidates g i | degrees g i=>
      have grp:=group g (fun j=>permitGate a ids B C s.colors[(a.cut (coords j).1).val] j mask x)
        (fun j=>code.candidate (s.denote (val one)).colors j mask x) (fun j=>(permit j).1) (fun j=>(permit j).2)
      exact ⟨by
        simp only [job,physicalWrite,applyPhysical,StoredFrame.denote,saved]
        exact congrArg (fun slots=>Frame.mk _ _ _ _ slots) grp.1,groupCost _ grp.2⟩
    | close g i | freeze g i=>exact ⟨by simp [job,physicalWrite,applyPhysical,StoredFrame.denote,saved],plain⟩

end MatchingPTAS.Resources.Serial
