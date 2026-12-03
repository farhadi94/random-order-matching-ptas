import MatchingPTAS.ResourceSerialFrameWrite
import MatchingPTAS.ResourceSerialStageClose

/-! The candidate, degree and close operations on a physical training slot.
Scoring a retained reference is an explicit charged argument. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open SamplingDriver
variable {n cap w u v : ℕ}

def vertexMask (test : Fin n→WithGates Bool) : WithGates (Vertices n) :=
  let keep:=fun j=>(test j).result
  ⟨⟨(List.finRange n).filter keep,(List.nodup_finRange n).filter keep⟩,∑j,(test j).gates⟩

theorem vertex_mask (test : Fin n→WithGates Bool) (keep : Fin n→Bool) (H : ℕ)
    (value : ∀j,(test j).result=keep j) (cost : ∀j,(test j).gates≤H) :
    (vertexMask test).result.rows.toFinset=Finset.univ.filter (fun j=>keep j) ∧
    (vertexMask test).gates≤n*H := by
  constructor
  · ext j;simp [vertexMask,value]
  · exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>cost j)).trans_eq (by simp)

def startScores (stage : Word u) (s : StoredSlot n cap w)
    (evaluate : List (Record n)→Fin n→WithGates (Bool×Word w)) : WithGates (StoredSlot n cap w) :=
  match s with
  | .reference prior (.live rows _)=>
    let active:=vertexMask (fun j : Fin n=>equal (fromNat u prior.stamp[j.val]) stage)
    let scores:=Vector.ofFn (fun j=>(evaluate rows j).result)
    ⟨.candidates prior active.result scores prior.loads,active.gates+∑j,(evaluate rows j).gates⟩
  | _=>⟨.stopped,0⟩

theorem start_scores (D : ℕ) (stage : Word u) (s : StoredSlot n cap w)
    (evaluate : List (Record n)→Fin n→WithGates (Bool×Word w)) (score : List (Record n)→Fin n→ℚ) (H : ℕ)
    (eq : ∀prior xs h,s=.reference prior (.live xs h)→∀j,loadValue D (evaluate xs j).result=score xs j)
    (cost : ∀prior xs h,s=.reference prior (.live xs h)→∀j,(evaluate xs j).gates≤H)
    (fits : ∀prior rows proof,s=.reference prior (.live rows proof) → ∀j : Fin n,prior.stamp[j.val]<2^u) :
    let job:=startScores stage s evaluate
    job.result.denote D=openCandidates (val stage) score (s.denote D) ∧ job.gates≤n*(3*u+H) := by
  intro job
  cases s with
  | reference prior box=>
    cases box with
    | stopped=>simp [job,startScores,StoredSlot.denote,openCandidates]
    | live rows room=>
      have cmp (j : Fin n) : (equal (fromNat u prior.stamp[j.val]) stage).result=decide (prior.stamp[j.val]=val stage) := by
        apply Bool.eq_iff_iff.mpr
        rw [(equal_spec ..).1,fromNat_val _ _ (fits prior rows room rfl j),decide_eq_true_eq]
      have cell:=vertex_mask (fun j : Fin n=>equal (fromNat u prior.stamp[j.val]) stage) _ (3*u) cmp
        (fun j=>(equal_spec ..).2.le)
      have balance : (Vector.ofFn (fun j=>(evaluate rows j).result)).map (loadValue D)=Vector.ofFn (score rows):=by
        apply Vector.ext;intro j hj;simpa only [Vector.getElem_map,Vector.getElem_ofFn] using eq prior rows room rfl ⟨j,hj⟩
      have sc : (∑j,(evaluate rows j).gates)≤n*H:= (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>cost prior rows room rfl j)).trans_eq (by simp)
      constructor
      · simp only [job,startScores,StoredSlot.denote,openCandidates,balance,cell.1,liveSet,StoredSnap.denote,decide_eq_true_eq]
      · exact (Nat.add_le_add cell.2 sc).trans_eq (by ring)
  | candidates | degrees | frozen | stopped=>simp [job,startScores,StoredSlot.denote,openCandidates]

def startDegrees (ids : n≤2^v) (one : Word w) : StoredSlot n cap w→WithGates (StoredSlot n cap w)
  | .candidates p T _ load=>
    let active:=vertexMask (fun j=>
      let old:=readVertex ids T j
      let light:=signedLT load[j.val] one
      let keep:=gAnd old.result light.result
      ⟨keep.result,old.gates+light.gates+keep.gates⟩)
    ⟨.degrees p active.result load (Vector.replicate n (false,zero w)),active.gates⟩
  | _=>⟨.stopped,0⟩

theorem start_degrees (ids : n≤2^v) (one : Word w) (pos : 0<val one) (s : StoredSlot n cap w) :
    (startDegrees ids one s).result.denote (val one)=openDegrees (s.denote (val one)) ∧
    (startDegrees ids one s).gates≤n*(n*(3*v)+6*w+3) := by
  cases s with
  | candidates p T score load=>
    let f (j : Fin n) : WithGates Bool:=
      let old:=readVertex ids T j
      let light:=signedLT load[j.val] one
      ⟨(gAnd old.result light.result).result,old.gates+light.gates+1⟩
    have value (j : Fin n) : (f j).result=decide (j∈T.rows.toFinset ∧ loadValue (val one) load[j.val]<1):=by
      apply Bool.eq_iff_iff.mpr;simp [f,gAnd,below_one one pos,(read_vertex ids T j).1]
    have cost (j : Fin n) : (f j).gates≤n*(3*v)+6*w+3:=by
      have a:=(read_vertex ids T j).2
      have b:=(signed_lt load[j.val] one pos).2
      dsimp [f];omega
    obtain ⟨sem,paid⟩:=vertex_mask f _ _ value cost
    have keep : (vertexMask f).result.rows.toFinset=T.rows.toFinset.filter
        (fun j=>((load.map (loadValue (val one)))[j.val])<1):=by
      rw [sem];ext j;simp
    have zs : (Vector.replicate n (false,zero w)).map (loadValue (val one))=Vector.replicate n 0:=by
      apply Vector.ext;intro j hj;simp [loadValue,signValue]
    exact ⟨by change WorkSlot.degrees _ (vertexMask f).result.rows.toFinset _ _=WorkSlot.degrees _ _ _ _
              rw [keep,zs],paid⟩
  | reference | degrees | frozen | stopped=>simp [startDegrees,StoredSlot.denote,openDegrees]

def closeSaved (ids : n≤2^v) (one cut : Word w) (stage next : Word u) :
    StoredSlot n cap w→WithGates (StoredSlot n cap w)
  | .degrees prior T load count=>
    let f:=fun (j : Fin n)=>
      let active:=readVertex ids T j
      let q:=finishCell one cut stage next (fromNat u prior.stamp[j.val]) prior.byLoad[j.val] active.result load[j.val] count[j.val]
      (q.1,active.gates+q.2)
    ⟨.frozen ⟨load,Vector.ofFn (fun j=>val (f j).1.1),Vector.ofFn (fun j=>(f j).1.2)⟩,∑j,(f j).2⟩
  | _=>⟨.stopped,0⟩

theorem close_saved (ids : n≤2^v) (one cut : Word w) (stage next : Word u) (pos : 0<val one)
    (successor : val next=val stage+1) (limit : ℚ) (fee : (val cut:ℤ)=⌊(val one:ℚ)*limit⌋)
    (s : StoredSlot n cap w) (fits : ∀prior T load count,s=.degrees prior T load count→∀j : Fin n,prior.stamp[j.val]<2^u) :
    (closeSaved ids one cut stage next s).result.denote (val one)=completeStage (val stage) limit (s.denote (val one)) ∧
    (closeSaved ids one cut stage next s).gates≤n*(n*(3*v)+12*w+7*u+12) := by
  cases s with
  | degrees prior T load count=>
    let active (j : Fin n):=readVertex ids T j
    let q (j : Fin n):=finishCell one cut stage next (fromNat u prior.stamp[j.val])
        prior.byLoad[j.val] (active j).result load[j.val] count[j.val]
    have info (j : Fin n):=finish_cell one cut stage next (fromNat u prior.stamp[j.val])
        prior.byLoad[j.val] (active j).result load[j.val] count[j.val] pos limit fee
    have live (j : Fin n) : (active j).result=true ↔ j∈T.rows.toFinset :=by
      simpa [active] using (read_vertex ids T j).1
    have stamp (j : Fin n) :=congrArg (fun z : Word u×Bool=>val z.1) (info j).1
    have mark (j : Fin n):=congrArg Prod.snd (info j).1
    constructor
    · change WorkSlot.frozen (StoredSnap.denote _ ⟨load,Vector.ofFn (fun j=>val (q j).1.1),Vector.ofFn (fun j=>(q j).1.2)⟩)=_
      simp only [StoredSnap.denote,StoredSlot.denote,completeStage,WorkSlot.frozen.injEq,State.mk.injEq,
        Vector.getElem_map,liveSet,true_and]
      constructor
      · apply Vector.ext;intro i hi;let j : Fin n:=⟨i,hi⟩
        have eq:=stamp j
        simp only [Vector.getElem_ofFn,Finset.mem_filter]
        simp only [q] at *
        by_cases keep:j∈T.rows.toFinset ∧ loadValue (val one) count[j.val]≤limit
        · have hit:=keep
          simp at hit
          simpa [Bool.and_eq_true,live,hit,keep,successor,fromNat_val _ _ (fits _ _ _ _ rfl j),j] using eq
        · have miss:=keep
          simp only [List.mem_toFinset] at miss
          simpa [Bool.and_eq_true,live,miss,keep,successor,fromNat_val _ _ (fits _ _ _ _ rfl j),j] using eq
      · apply Vector.ext;intro i hi;let j : Fin n:=⟨i,hi⟩
        simpa [Vector.getElem_ofFn,StoredSnap.denote,q,fromNat_val _ _ (fits _ _ _ _ rfl j),j] using mark j
    · have per (j : Fin n) : (active j).gates+(q j).2≤n*(3*v)+12*w+7*u+12 :=by
        have a:=(read_vertex ids T j).2;have b:=(info j).2
        change (active j).gates≤_ at a;change (q j).2≤_ at b;omega
      exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>per j)).trans_eq (by simp)
  | reference | candidates | frozen | stopped=>simp [closeSaved,StoredSlot.denote,completeStage]

end MatchingPTAS.Resources.Serial
