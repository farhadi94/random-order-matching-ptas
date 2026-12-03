import MatchingPTAS.CausalGroupDigits

/-! The complete physical trajectory of a price test has a representation
using the same single uniform tape as the acquisition theorem. Only the
record order within each dated set and the other frame operations remain
in the conditional continuation. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources ClockHistory SamplingDriver
open scoped Classical
variable {n k cap b m : ℕ}

def groupStages (g : Fin k) (digits : ℕ→ℕ) : ℕ→ℕ→List (Window k×Request)
  | 0,_=>[]
  | l+1,i=>(stageRequests g i (digits i)++[(.close g i,.boundary)])++groupStages g digits l (i+1)

def givenTape (X : TrainingTest n m) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (D : ℕ) (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) :
    (l i : ℕ)→X.Tape l i→Position n k cap b→PMF (Position n k cap b)
  | 0,_,_,s=>PMF.pure s
  | l+1,i,(w,z,tail),s=>
    (givenDigits c guard D id tab g i (X.digits i) s w z).bind fun y=>
    (physicalRequests c guard D id tab [(.close g i,.boundary)] y).bind fun v=>
    givenTape X c guard D id tab g l (i+1) tail v

theorem tape_succ_bind {T : Type} (X : TrainingTest n m) (pos : ∀i,0<X.digits i) (l i : ℕ)
    (next : X.Tape (l+1) i→PMF T) :
    (trainingTapeLaw X pos (l+1) i).bind next=(trainingTapeLaw X pos 1 i).bind (fun h=>
      (trainingTapeLaw X pos l (i+1)).bind (fun tail=>next (h.1,h.2.1,tail))) := by
  apply PMF.ext;intro x
  apply (ENNReal.toReal_eq_toReal_iff' ((PMF.bind _ _).apply_ne_top x) ((PMF.bind _ _).apply_ne_top x)).mp
  rw [←PMF.toOuterMeasure_apply_singleton,←PMF.toOuterMeasure_apply_singleton,trainingTape_event,trainingTape_event]
  simp_rw [trainingTape_event]
  rfl

theorem supported_bind {S T : Type} (p : PMF S) (f g : S→PMF T) (eq : ∀s∈p.support,f s=g s) :
    p.bind f=p.bind g := by
  apply PMF.ext;intro x;rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr;intro s;by_cases h : s∈p.support
  · rw [eq s h]
  · rw [(p.apply_eq_zero_iff s).mpr h,zero_mul,zero_mul]

theorem actual_group_tape (X : TrainingTest n m) (pos : ∀i,0<X.digits i) (G : GraphInput n)
    (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (tab : Fin m→EdgeTicket k D) (g : Fin k) (l i : ℕ) (s : Position n k cap b) (ok : consumed G s)
    (large : ∀ a, i ≤ a → a < i + l → 2≤X.digits a)
    (rates : ∀ a, i ≤ a → a < i + l → c.referenceRate g a=1/(X.digits a:ℚ)) :
    physicalRequests c guard D id tab (groupStages g X.digits l i) s=
      (trainingTapeLaw X pos l i).bind (fun d=>givenTape X c guard D id tab g l i d s) := by
  induction l generalizing i s with
  | zero=>simp [groupStages,physicalRequests,stateBefore,givenTape,PMF.bind_const]
  | succ l ih=>
    let raw:=physicalRequests c guard D id tab
    let before:=stageRequests g i (X.digits i)++[(.close g i,.boundary)]
    let tail:=groupStages g X.digits l (i+1)
    let kt:=trainingTapeLaw X pos l (i+1)
    let go:=givenTape X c guard D id tab g l (i+1)
    have after : (raw before s).bind (raw tail)=(raw before s).bind (fun y=>kt.bind (fun z=>go z y)) := by
      apply supported_bind;intro y hy
      exact ih (i+1) y (requests_valid G c guard D id tab before s ok y hy)
        (fun a ha ha'=>large a (by omega) (by omega)) (fun a ha ha'=>rates a (by omega) (by omega))
    have first:=physical_pair_law X pos G c guard D id tab g i (large i le_rfl (by omega)) s ok (rates i le_rfl (by omega))
    change raw (before++tail) s=_
    rw [show raw (before++tail) s=(raw before s).bind (raw tail) from requests_append ..,after]
    have pending : raw before s=(trainingTapeLaw X pos 1 i).bind (fun h=>
        (givenDigits c guard D id tab g i (X.digits i) s h.1 h.2.1).bind
          (raw [(.close g i,.boundary)])) := by
      unfold raw before
      rw [requests_append,first,PMF.bind_bind]
    rw [pending,tape_succ_bind X pos l i (fun d=>givenTape X c guard D id tab g (l+1) i d s)]
    simp only [PMF.bind_bind]
    congr 1;funext h
    let recs:=givenDigits c guard D id tab g i (X.digits i) s h.1 h.2.1
    let close:=raw [(.close g i,.boundary)]
    change recs.bind (fun u=>(close u).bind (fun y=>kt.bind (fun z=>go z y)))=
      kt.bind (fun z=>recs.bind (fun y=>(close y).bind (go z)))
    rw [←PMF.bind_bind,PMF.bind_comm (recs.bind close) kt]
    simp only [PMF.bind_bind]

end MatchingPTAS.CausalCall
