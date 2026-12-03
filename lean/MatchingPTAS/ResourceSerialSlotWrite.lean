import MatchingPTAS.ResourceSerialStore
import MatchingPTAS.ResourceSerialPermission

/-! A complete physical training-slot arrival on a representation by
fixed-denominator signed registers. Unmodified fields are shared. -/
namespace MatchingPTAS.Resources.Serial
open SamplingDriver
variable {n cap w v : ℕ}

structure StoredSnap (n w : ℕ) where
  loads : Vector (Bool×Word w) n
  stamp : Vector ℕ n
  byLoad : Vector Bool n

def StoredSnap.denote (D : ℕ) (s : StoredSnap n w) : State n :=
  ⟨s.loads.map (loadValue D),s.stamp,s.byLoad⟩

inductive StoredSlot (n cap w : ℕ)
  | reference (prior : StoredSnap n w) (markers : Box (Record n) cap)
  | candidates (prior : StoredSnap n w) (active : Vertices n) (score load : Vector (Bool×Word w) n)
  | degrees (prior : StoredSnap n w) (active : Vertices n) (load count : Vector (Bool×Word w) n)
  | frozen (prior : StoredSnap n w)
  | stopped

def StoredSlot.denote (D : ℕ) : StoredSlot n cap w→WorkSlot n cap
  | .reference s b=>.reference (s.denote D) b
  | .candidates s T score load=>.candidates (s.denote D) T.rows.toFinset (score.map (loadValue D)) (load.map (loadValue D))
  | .degrees s T load count=>.degrees (s.denote D) T.rows.toFinset (load.map (loadValue D)) (count.map (loadValue D))
  | .frozen s=>.frozen (s.denote D)
  | .stopped=>.stopped

def storedOk (one : Word w) (e : Edge n) : StoredSlot n cap w→Prop
  | .candidates _ _ score loads=>
      val loads[e.lo.val].2+val score[e.hi.val].2<2^w ∧ val loads[e.hi.val].2+val score[e.lo.val].2<2^w
  | .degrees _ _ _ count=>
      val count[e.lo.val].2+val one<2^w ∧ val count[e.hi.val].2+val one<2^w
  | _=>True

def storedArrival (ids : n≤2^v) (u : ℕ) (capFit : cap<2^u) (one : Word w) (yes : Bool)
    (x : Record n) (s : StoredSlot n cap w) : WithGates (StoredSlot n cap w) :=
  if yes then
    match s with
    | .reference p box=>let g:=offerCell u capFit box x;⟨.reference p g.result,g.gates⟩
    | .candidates p T score load=>let g:=updateCells ids T load score x.edge
                                  ⟨.candidates p T score g.result,g.gates⟩
    | .degrees p T load count=>let g:=updateCells ids T count (Vector.replicate n (false,one)) x.edge
                               ⟨.degrees p T load g.result,g.gates⟩
    | .frozen p=>⟨.frozen p,0⟩
    | .stopped=>⟨.stopped,0⟩
  else ⟨s,0⟩

def endpointWork (n v w u : ℕ) := 6*u+1+6*(n*(3*v))+1+2*(12*w+1)+2*(n*(3*v+4+4*w))

theorem stored_arrival (ids : n≤2^v) (u : ℕ) (capFit : cap<2^u) (one : Word w) (pos : 0<val one)
    (yes : Bool) (x : Record n) (s : StoredSlot n cap w) (room : storedOk one x.edge s) :
    let job:=storedArrival ids u capFit one yes x s
    job.result.denote (val one)=onArrival (s.denote (val one)) yes x ∧ job.gates≤endpointWork n v w u := by
  intro job
  cases yes with
  | false=>simp [job,storedArrival,onArrival]
  | true=>
    cases s with
    | reference prior box=>
      obtain ⟨eq,c⟩:=offer_cell u capFit box x
      simp only [job,storedArrival,if_true,StoredSlot.denote,onArrival,Bool.not_true,Bool.false_eq_true,if_false,eq,true_and]
      apply c.trans;dsimp [endpointWork];omega
    | frozen | stopped=>simp [job,storedArrival,StoredSlot.denote,onArrival]
    | candidates prior T score load=>
      obtain ⟨eq,c⟩:=update_cells ids T load score x.edge (val one) room.1 room.2
      simp only [job,storedArrival,if_true,StoredSlot.denote,onArrival,Bool.not_true,Bool.false_eq_true,if_false,Vector.getElem_map,eq]
      exact ⟨trivial,c.trans (by dsimp [endpointWork];omega)⟩
    | degrees prior T load count=>
      let fees:=Vector.replicate n (false,one)
      have lo : val count[x.edge.lo.val].2+val fees[x.edge.hi.val].2<2^w:=by simpa [fees] using room.1
      have hi : val count[x.edge.hi.val].2+val fees[x.edge.lo.val].2<2^w:=by simpa [fees] using room.2
      obtain ⟨eq,c⟩:=update_cells ids T count fees x.edge (val one) lo hi
      have fee (j : Fin n) : loadValue (val one) fees[j.val]=1:=by simp [fees,loadValue,signValue,pos.ne']
      simp only [fee] at eq
      simp only [job,storedArrival,if_true,StoredSlot.denote,onArrival,Bool.not_true,Bool.false_eq_true,if_false]
      exact ⟨congrArg (WorkSlot.degrees (prior.denote (val one)) T.rows.toFinset (load.map (loadValue (val one)))) eq,c.trans (by dsimp [endpointWork];omega)⟩

end MatchingPTAS.Resources.Serial
