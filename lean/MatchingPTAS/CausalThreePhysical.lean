import MatchingPTAS.CausalThreeWindowDates
import MatchingPTAS.CausalPhysicalReplay
import MatchingPTAS.CausalWindowState

/-! A full actual training stage, including every intervening original
record, every observation by concurrent other tests, and future calls. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Concentration ClockHistory
open scoped Classical
variable {n k cap b m : ℕ}

private theorem shuffle_stages {S B C T R : Type} (first : PMF S) (b : PMF B) (c : PMF C)
    (mid : B→S→PMF T) (last : B→C→T→PMF R) :
    first.bind (fun s=> b.bind (fun x=>(mid x s).bind (fun v=>c.bind (fun y=>last x y v))))=
      b.bind (fun x=>c.bind (fun y=>first.bind (fun s=>(mid x s).bind (last x y)))) := by
  rw [PMF.bind_comm first b]
  congr 1;funext x
  rw [←PMF.bind_bind,PMF.bind_comm (first.bind (mid x)) c]
  congr 1;funext y
  rw [PMF.bind_bind]

def inOrder {A S : Type} [DecidableEq A] (U : Finset A) (go : List A→PMF S) := (orderKernel U).bind go

def datedContinuation {T : Type} (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (g : Fin k) (i : ℕ)
    (build : List (Record n)→FullHistory n k cap b) (further : FullHistory n k cap b→Finset (Record n)→PMF T)
    (d : StageDates (Record n)) : PMF T :=
  (inOrder d.first (followingRows c guard D id t (.reference g i) (build d.replay))).bind fun s=>
    (inOrder d.second (staticCell c guard D id t (.candidates g i) (PMF.pure s))).bind fun u=>
      (inOrder d.third (staticCell c guard D id t (.degrees g i) (PMF.pure u))).bind fun v=>further v d.rest

def stageRequests (g : Fin k) (i t : ℕ) : List (Window k×Request) :=
  [(.reference g i,.random ((1:ℚ)/t)),(.candidates g i,.random ((1:ℚ)/((t:ℚ)-1))),(.degrees g i,.random ((1:ℚ)/t))]

theorem three_digits_for_entry {T : Type} (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (table : Fin m→EdgeTicket k D) (g : Fin k) (i t : ℕ) (big : 2≤t)
    (h : FullHistory n k cap b) (build : List (Record n)→FullHistory n k cap b)
    (old : List (Record n)) (U : Finset (Record n))
    (rewind : tracedOp c guard (.boundary (.reference g i)) h=(replayCoins ((1:ℚ)/t) old).map build) (simple : (old.map Record.edge).Nodup)
    (apart : ∀x∈old,∀y∈U,x.edge≠y.edge) (next : FullHistory n k cap b→Finset (Record n)→PMF T) (E : Set T) :
    let ids:=fun (x : Record n)=>id x.edge
    let op:=fun w f xs=>staticCell c guard D id table w (PMF.pure f) xs
    let pay:=datedContinuation c guard D id table g i build next
    (((stateBefore ids op (stageRequests g i t) h U).bind (fun out=>next out.1 out.2)).toOuterMeasure E).toReal=
      digitMean m t (fun a=>digitMean m t (fun b=>((pay (stageDates ids old U
        (fun j=>pairMark (a j)) (fun j=>degreeMark (b j)))).toOuterMeasure E).toReal)) := by
  intro ids op pay
  let p:=(1:ℚ)/t
  let q:=(1:ℚ)/((t:ℚ)-1)
  have tt : (2:ℚ)≤t:=by exact_mod_cast big
  have tp : (0:ℚ)<t:=by linarith
  have sub : (0:ℚ)<(t:ℚ)-1:=by linarith
  have pp : 0≤p ∧ p≤1:=⟨(div_pos zero_lt_one tp).le,(div_le_one tp).mpr (by linarith)⟩
  have qq : 0≤q ∧ q≤1:=⟨(div_pos zero_lt_one sub).le,(div_le_one sub).mpr (by linarith)⟩
  have correct (x : ℚ) (unit : 0≤x ∧ x≤1) : requestFraction (.random x)=x:=by
    simp [requestFraction,clippedChance,max_eq_right unit.1,min_eq_right unit.2]
  let field (v : ℚ):=independentFields (fun _ : Fin m=>Resources.coin v)
  let pickup (V : Finset (Record n)) (x : Fin m→Bool):=markedSubset ids V x
  let tail : FullHistory n k cap b→Finset (Record n)→PMF T := fun v rem=>
    (field q).bind (fun b=>(inOrder (pickup rem b) (op (.candidates g i) v)).bind (fun w=>
      (field p).bind (fun d=>(inOrder (pickup (rem \ pickup rem b) d) (op (.degrees g i) w)).bind
        (fun z=>next z ((rem \ pickup rem b) \ pickup (rem \ pickup rem b) d)))))
  have raw : (stateBefore ids op (stageRequests g i t) h U).bind (fun out=>next out.1 out.2)=
      (field p).bind (fun a=>(orderKernel (pickup U a)).bind (fun xs=>
        (op (.reference g i) h xs).bind (fun v=>tail v (U \ pickup U a)))) := by
    have cp : requestFraction (.random ((1:ℚ)/t))=p:=correct p pp
    have cq : requestFraction (.random ((1:ℚ)/((t:ℚ)-1)))=q:=correct q qq
    simp only [stageRequests,stateBefore,cp,cq,tail,field,inOrder,pickup,PMF.bind_bind,PMF.pure_bind]
  rw [raw,shared_window c guard D id table (.reference g i) p h old U build rewind simple apart tail]
  let normal := (field p).bind fun a=>(field q).bind fun b=>(field p).bind fun d=>pay (boolDates ids old U a b d)
  have seq : (field p).bind (fun a=>(orderKernel (pickup U a)).bind (fun xs=>
      (followingRows c guard D id table (.reference g i) (build (old.filter (fun x=>a (id x.edge))).reverse) xs).bind
        (fun v=>tail v (U \ pickup U a))))=normal := by
    unfold normal
    congr 1;funext a
    let R:=pickup U a
    let rem:=U \ R
    let go:=fun xs=>followingRows c guard D id table (.reference g i) (build (old.filter (fun x=>a (id x.edge))).reverse) xs
    let mid (mask : Fin m→Bool) (v : FullHistory n k cap b) :=inOrder (pickup rem mask) (op (.candidates g i) v)
    let last (mask d : Fin m→Bool) (v : FullHistory n k cap b) :=
      (inOrder (pickup (rem \ pickup rem mask) d) (op (.degrees g i) v)).bind
        (fun z=>next z ((rem \ pickup rem mask) \ pickup (rem \ pickup rem mask) d))
    rw [←PMF.bind_bind]
    exact shuffle_stages (inOrder R go) (field q) (field p) mid last
  rw [seq]
  unfold normal
  simp only [field,finite_bind_event,field_mean]
  exact three_physical_dates ids old U t big (fun d=>((pay d).toOuterMeasure E).toReal)

theorem actual_three_digits {T : Type} (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (table : Fin m→EdgeTicket k D) (g : Fin k) (i t : ℕ) (big : 2≤t)
    (h : FullHistory n k cap b) (s : Frame n k cap b) (alive : h.current=some s)
    (old : List (Record n)) (U : Finset (Record n)) (rows : old=(visible c s g).filter (surviving s.censors[g.val]))
    (rate : c.referenceRate g i=(1:ℚ)/t) (simple : (old.map Record.edge).Nodup)
    (apart : ∀x∈old,∀y∈U,x.edge≠y.edge) (next : FullHistory n k cap b→Finset (Record n)→PMF T) (E : Set T) :
    let ids:=fun (x : Record n)=>id x.edge
    let op:=fun w f xs=>staticCell c guard D id table w (PMF.pure f) xs
    let build:=fun hits=>boundaryFrame c guard h (.reference g i) hits (fromReference c s g hits)
    let pay:=datedContinuation c guard D id table g i build next
    (((stateBefore ids op (stageRequests g i t) h U).bind (fun out=>next out.1 out.2)).toOuterMeasure E).toReal=
      digitMean m t (fun a=>digitMean m t (fun b=>((pay (stageDates ids old U
        (fun j=>pairMark (a j)) (fun j=>degreeMark (b j)))).toOuterMeasure E).toReal)) := by
  intro ids op build pay
  have eq : tracedOp c guard (.boundary (.reference g i)) h=(replayCoins ((1:ℚ)/t) old).map build:=by
    rw [reference_action c guard g i h s alive,rate,rows]
  exact three_digits_for_entry c guard D id table g i t big h build old U eq simple apart next E

end MatchingPTAS.CausalCall
