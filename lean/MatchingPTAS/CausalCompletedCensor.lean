import MatchingPTAS.CausalCensorHistory
import MatchingPTAS.CausalArchiveExperiment

/-! At an intermediate live boundary after the sole marking window, the
actual stored censor is exactly the endpoints of the EOF journal marker.
The window may be in the distant past of an adaptive price test. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength EndpointSample
open scoped Classical NNReal
variable {n k cap b m D : ℕ}

theorem cut_after_marker {A B : Type} (f : A→B) (v : B) (old xs ys tail : List A) (u : A)
    (inc : v∈xs.map f) (before : v∉old.map f)
    (eq : xs++ys=(old++[u])++tail) : ∃mid,xs=(old++[u])++mid ∧ tail=mid++ys := by
  have left : xs <+: (old++[u])++tail:=⟨ys,eq⟩
  have right : old <+: (old++[u])++tail:=⟨u::tail,by simp [List.append_assoc]⟩
  have lt : old.length<xs.length:=by
    by_contra! small
    have contained:=List.prefix_of_prefix_length_le left right small
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp inc
    exact before (List.mem_map.mpr ⟨a,contained.sublist.subset ha,rfl⟩)
  have has : old++[u] <+: xs:=List.prefix_of_prefix_length_le ⟨tail,rfl⟩ left (by simp;omega)
  obtain ⟨mid,split⟩:=has
  refine ⟨mid,split.symm,?_⟩
  rw [←split,List.append_assoc] at eq
  exact (List.append_cancel_left eq).symm

theorem completed_censor (G : GraphInput n) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (D : ℕ) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k)
    (q : ℚ) (ok : 0≤q ∧ q≤1) (p : ℝ≥0) (hp : p≤1) (cast : (q:ℝ)=(p:ℝ)) (rate : c.originalRate g=q)
    (ref : ∀v x,c.ref g v x=beforeHit g.val v) (old xs ys tail : List (Window k×Request))
    (inc : .mark g∈xs.map Prod.fst) (before : .mark g∉old.map Prod.fst) (after : .mark g∉tail.map Prod.fst)
    (same : xs++ys=(old++[(.mark g,.random q)])++tail)
    (h : FullHistory n k cap b) (born : h∈(tracedStart colors shapeGuard).support)
    (visit : Position n k cap b) (ago : visit∈(physicalRequests c shapeGuard D id tab xs (h,G.records)).support)
    (f : Frame n k cap b) (on : visit.1.current=some f) (z : Master n k cap b m D)
    (path : z∈((physicalRequests c shapeGuard D id tab ys visit).bind (finishMaster c shapeGuard D id tab)).support) :
    f.censors[g.val]=coveredVertices (edgeSet (journalMarks c g z.2)) := by
  obtain ⟨mid,sl,rest⟩:=cut_after_marker Prod.fst (.mark g) old xs ys tail (.mark g,.random q) inc before same
  rw [sl,requests_append,requests_append] at ago
  obtain ⟨y,first,within⟩:=(PMF.mem_support_bind_iff _ _ _).mp ago
  obtain ⟨s,past,marked⟩:=(PMF.mem_support_bind_iff _ _ _).mp first
  have valid:=requests_valid G c shapeGuard D id tab old (h,G.records) (initial_ready colors shapeGuard G g.val h born).2 s past
  rw [original_mark_law G c shapeGuard D id tab g s valid q ok p hp cast rate] at marked
  obtain ⟨a,_,sample⟩:=(PMF.mem_support_bind_iff _ _ _).mp marked
  have quiet : .mark g∉mid.map Prod.fst ∧ .mark g∉ys.map Prod.fst:=by
    rw [rest,List.map_append,List.mem_append,not_or] at after;exact after
  have was : y.1.current≠none:=by
    obtain ⟨t,_,_,go⟩:=calendar_prefix_witness c shapeGuard id tab mid y visit within
    intro off
    have stop:=stopped_persists c shapeGuard D id tab t.1 y.1 visit.1 off go
    rw [on] at stop;contradiction
  have wasOn : s.1.current≠none:=fun off=>was (given_mark_stopped c shapeGuard id tab g s y a off sample)
  obtain ⟨entry,entered⟩:∃f,s.1.current=some f:=by cases e:s.1.current <;> simp_all
  obtain ⟨term,done⟩:∃f,y.1.current=some f:=by cases e:y.1.current <;> simp_all
  have censor:=(original_mark_censor c shapeGuard D id tab g s y entry term a ref entered done sample).1
  rw [mark_censor_until c shapeGuard id tab g mid quiet.1 y visit term f done on within,censor]
  rw [marker_free_tail c shapeGuard id tab ys g quiet.2 visit z path,marker_free_prefix c shapeGuard id tab mid g quiet.1 y visit within,
    original_mark_journal c shapeGuard D id tab g s y entry a entered was sample ref,marker_free_prefix c shapeGuard id tab old g before _ s past]
  simp [journalMarks,initial_log colors shapeGuard h born,edgeSet,fixedReference]

end MatchingPTAS.CausalCall
