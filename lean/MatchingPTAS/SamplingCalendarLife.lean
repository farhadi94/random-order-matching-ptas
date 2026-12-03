import MatchingPTAS.SamplingDatedStage

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources SamplingDriver ClockHistory
variable {n k cap b m : ℕ}

theorem dated_close_guard (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (i : ℕ)
    (v u : Position n k cap b) (f : Frame n k cap b)
    (close : u∈(physicalRequests c guard D id tab [(.close g i,.boundary)] v).support)
    (on : u.1.current=some f) : guard f=true := by
  apply checked_nonempty c guard D id tab [.boundary (.close g i)] v.1 u.1 f (by simp) _ on
  have yes:=(control_witness c guard D id tab (.close g i) v u close).2
  simpa only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] using yes

theorem dated_before_live (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (i : ℕ)
    (s v u : Position n k cap b) (d : StageDates (Record n))
    (seen : SeenStage c guard D id tab g i s v d)
    (close : u∈(physicalRequests c guard D id tab [(.close g i,.boundary)] v).support)
    (live : u.1.current≠none) : s.1.current≠none := by
  intro off
  apply live
  have rows (w : Window k) (xs : List (Record n)) (a z : FullHistory n k cap b)
      (p : z∈(followingRows c guard D id tab w a xs).support) (h : a.current=none) : z.current=none :=
    stopped_persists c guard D id tab (xs.map (.arrival (some w))) a z h (by simpa only [followingRows,staticRun,PMF.pure_bind] using p)
  have cell (w : Window k) (xs : List (Record n)) (a z : FullHistory n k cap b)
      (p : z∈(staticCell c guard D id tab w (PMF.pure a) xs).support) (h : a.current=none) : z.current=none :=
    stopped_persists c guard D id tab (cellOps w xs) a z h (by simpa only [staticCell,staticRun,cellOps,PMF.pure_bind] using p)
  have a:=rows _ _ _ _ seen.visitReference (by simp [startRef,off,recordEvent])
  have b:=cell _ _ _ _ seen.visitCandidate a
  have z:=cell _ _ _ _ seen.visitDegree b
  apply stopped_persists c guard D id tab [.boundary (.close g i)] v.1 u.1 z
  simpa only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] using
    (control_witness c guard D id tab (.close g i) v u close).2

theorem calendar_live (X : TrainingTest n m) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (D : ℕ) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k)
    (l i : ℕ) (t : X.Tape l i) (s out : Position n k cap b)
    (path : calendarPath X c guard D id tab g l i t s out) (live : out.1.current≠none) : s.1.current≠none := by
  induction l generalizing i s with
  | zero=>exact path ▸ live
  | succ l ih=>
    obtain ⟨w,z,r⟩:=t
    obtain ⟨v,u,⟨seen⟩,cl,tail⟩:=path
    exact dated_before_live c guard D id tab g i s v u _ seen cl (ih _ r u tail)

end MatchingPTAS.CausalCall
