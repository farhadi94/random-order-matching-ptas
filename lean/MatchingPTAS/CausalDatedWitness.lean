import MatchingPTAS.CausalInitialDate

/-! Deterministic witnesses in the support of the conditional calendar.
These include all offered original rows and the exact replay list,
including when another slot receives a simultaneous vote. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources ClockHistory SamplingDriver PrefixOrders
open scoped Classical
variable {n k cap b m : ℕ}

def physicalDates (c : CopyCode n k cap b) (id : Edge n ↪ Fin m) (g : Fin k) (s : Position n k cap b)
    {t : ℕ} (w z : Fin m→Fin t) :=
  stageDates (fun (x : Record n)=>id x.edge) (stageOld c g s.1) s.2 (fun e=>pairMark (w e)) (fun e=>degreeMark (z e))

structure SeenStage (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (tab : Fin m→EdgeTicket k D) (g : Fin k) (i : ℕ) (s out : Position n k cap b) (d : StageDates (Record n)) where
  first : List (Record n)
  second : List (Record n)
  third : List (Record n)
  firstOrder : first∈orders d.first
  secondOrder : second∈orders d.second
  thirdOrder : third∈orders d.third
  firstEnd : FullHistory n k cap b
  secondEnd : FullHistory n k cap b
  visitReference : firstEnd∈(followingRows c guard D id tab (.reference g i) (startRef c guard g i s.1 d.replay) first).support
  visitCandidate : secondEnd∈(staticCell c guard D id tab (.candidates g i) (PMF.pure firstEnd) second).support
  visitDegree : out.1∈(staticCell c guard D id tab (.degrees g i) (PMF.pure secondEnd) third).support
  unread : out.2=d.rest

theorem dated_witness (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (tab : Fin m→EdgeTicket k D) (g : Fin k) (i t : ℕ) (s out : Position n k cap b) (w z : Fin m→Fin t)
    (yes : out∈(givenDigits c guard D id tab g i t s w z).support) :
    Nonempty (SeenStage c guard D id tab g i s out (physicalDates c id g s w z)) := by
  obtain ⟨a,ha,more⟩:=(PMF.mem_support_bind_iff _ _ _).mp yes
  obtain ⟨xs,hxs,hx⟩:=(PMF.mem_support_bind_iff _ _ _).mp ha
  obtain ⟨b,hb,last⟩:=(PMF.mem_support_bind_iff _ _ _).mp more
  obtain ⟨ys,hys,hy⟩:=(PMF.mem_support_bind_iff _ _ _).mp hb
  obtain ⟨u,hu,final⟩:=(PMF.mem_support_bind_iff _ _ _).mp last
  obtain ⟨zs,hzs,hz⟩:=(PMF.mem_support_bind_iff _ _ _).mp hu
  have eq:= (PMF.mem_support_pure_iff _ _).mp final
  subst out
  exact ⟨⟨xs,ys,zs,(PMF.mem_support_uniformOfFinset_iff _ _).mp hxs,(PMF.mem_support_uniformOfFinset_iff _ _).mp hys,
    (PMF.mem_support_uniformOfFinset_iff _ _).mp hzs,a,b,hx,hy,hz,rfl⟩⟩

def calendarPath (X : TrainingTest n m) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (D : ℕ) (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) :
    (l i : ℕ)→X.Tape l i→Position n k cap b→Position n k cap b→Prop
  | 0,_,_,s,out=>out=s
  | l+1,i,(w,z,d),s,out=>∃v u,
      Nonempty (SeenStage c guard D id tab g i s v (physicalDates c id g s w z)) ∧
      u∈(physicalRequests c guard D id tab [(.close g i,.boundary)] v).support ∧
      calendarPath X c guard D id tab g l (i+1) d u out

theorem tape_path (X : TrainingTest n m) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (D : ℕ) (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (l i : ℕ) (d : X.Tape l i)
    (s out : Position n k cap b) (yes : out∈(givenTape X c guard D id tab g l i d s).support) :
    calendarPath X c guard D id tab g l i d s out := by
  induction l generalizing i s with
  | zero=>exact (PMF.mem_support_pure_iff _ _).mp yes
  | succ l ih=>
    obtain ⟨w,z,d⟩:=d
    obtain ⟨v,hv,more⟩:=(PMF.mem_support_bind_iff _ _ _).mp yes
    obtain ⟨u,hu,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp more
    exact ⟨v,u,dated_witness c guard D id tab g i (X.digits i) s v w z hv,hu,ih _ d u tail⟩

theorem mark_witness (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (tab : Fin m→EdgeTicket k D) (g : Fin k) (s out : Position n k cap b) (a : Fin m→Bool)
    (yes : out∈(givenMark c guard D id tab g s a).support) :
    let V:=markedSubset (fun (x : Record n)=>id x.edge) s.2 a
    let replay:=((markOld c g s.1).filter (fun x=>a (id x.edge))).reverse
    ∃xs∈orders V,out.2=s.2 \ V ∧ out.1∈(followingRows c guard D id tab (.mark g) (markStart c guard g s.1 replay) xs).support := by
  intro V replay
  obtain ⟨xs,hxs,y⟩:=(PMF.mem_support_bind_iff _ _ _).mp yes
  obtain ⟨u,hu,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp y
  subst out;exact ⟨xs,(PMF.mem_support_uniformOfFinset_iff _ _).mp hxs,rfl,hu⟩

end MatchingPTAS.CausalCall
