import MatchingPTAS.WeightRouterEOFFair

/-! Construct the labeled child return lists from their physical bank or
buffer traversal. This discharges the two child-array hypotheses of
the physical terminal packet law for the fair machine. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Finset UnknownLength
variable {n b : ℕ}

structure ChildArrayDecoder (A:Labeled n) where
  rows:A.core.State→List (Record n)
  unique:∀s,(rows s).Nodup
  observation:∀s,PMF.pure ((rows s).toFinset)=A.finish s

def chosenRows (source:List (Record n)) (selected:Finset (Edge n)) :=
  (source.filter (fun r=>r.edge∈selected)).dedup

theorem chosen_rows (source:List (Record n)) (selected:Finset (Edge n)) :
    (chosenRows source selected).Nodup ∧ (chosenRows source selected).toFinset=source.toFinset.filter (fun r=>r.edge∈selected):=by
  refine ⟨List.nodup_dedup _,?_⟩
  ext r;simp [chosenRows]

def archiveRows {k cap:ℕ} (pick:Bank n k cap→Fin k→Record n→Bool) (units:Record n→ℕ) (L W:ℕ) :
    ChildArrayDecoder (labeledArchive pick units L W) where
  rows := fun bank=>chosenRows (retained bank) (finishBank bank units L W)
  unique := fun _=>(chosen_rows ..).1
  observation := fun _=>congrArg PMF.pure (chosen_rows ..).2

def frameRows {k cap d:ℕ} (code:CopyCode n k cap d) : Option (Frame n k cap d)→List (Record n)
  | none=>[]
  | some f=>let bank:Bank n k cap:=fun j=>f.boxes[j.val]
            chosenRows (retained bank) (finishBank bank code.units code.radius code.weightBound)

def fairRows {k cap d c:ℕ} (code:CopyCode n k cap d) (guard:Frame n k cap d→Bool)
    (colors:CoinPlan (Vector (Finset (Fin n)) d) c) (ss:List (Resources.Window k×Resources.Request)) (N t:ℕ) :
    ChildArrayDecoder (Resources.fairLabeled code guard colors ss N t) where
  rows:=fun s=>frameRows code s.2
  unique:=fun s=>by cases s.2 with | none=>exact List.nodup_nil | some f=>exact (chosen_rows ..).1
  observation:=fun s=>by
    change PMF.pure (frameRows code s.2).toFinset=PMF.pure (frameLabels code s.2)
    cases s.2 with | none=>rfl | some f=>exact congrArg PMF.pure (chosen_rows ..).2

def bankRows {d:ℕ} (children:Fin d→Labeled n) (N:Fin d→ℕ) (pick:ℕ→Fin d) (cap L W:ℕ)
    (concrete:∀i,ChildArrayDecoder (children i)) : ChildArrayDecoder (polyBank children N pick cap L W) where
  rows:=fun s=>if s.count≤cap then chosenRows s.buf (bufferAnswer L W s.buf) else (concrete (pick s.count)).rows (s.branch (pick s.count))
  unique:=fun _=>by split <;> first | exact (chosen_rows ..).1 | exact (concrete _).unique _
  observation:=fun s=>by
    change PMF.pure (List.toFinset (if s.count≤cap then chosenRows s.buf (bufferAnswer L W s.buf) else (concrete (pick s.count)).rows (s.branch (pick s.count))))=(if s.count≤cap then PMF.pure (bufferRecords L W s.buf) else _)
    by_cases small:s.count≤cap
    · simp only [if_pos small];exact congrArg PMF.pure (chosen_rows ..).2
    · simp only [if_neg small];exact (concrete _).observation _

def horizonRows (threshold L W:ℕ) (big:ℕ→Labeled n) (N:ℕ) (concrete:∀j,ChildArrayDecoder (big j)) :
    ChildArrayDecoder (byHorizon n threshold L W big N):=by
  unfold byHorizon
  split
  · apply bankRows
    exact fun _=>archiveRows (fun (_ : Bank n 0 0) _ _=>false) (fun _=>1) 0 0
  · exact concrete _

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks WeightSparseBank

def fairEOFDecoder {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts:ℕ) :
    ChildArrayDecoder (routedFairChild t hb I n h Q threshold shortRadius endRadius attempts):=by
  apply bankRows
  intro j
  apply horizonRows
  intro N
  exact fairRows ..

theorem actual_fair_packet {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts:ℕ) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    let D:=fairEOFDecoder t hb I n h Q threshold shortRadius endRadius attempts
    ∀s:State (Key b) A.core.State,∀keys:List (Key b),∀same:keys.toFinset=s.layout.keys,∀once:keys.Nodup,
      let K:=s.layout.keys
      let μ:=drawByIndex K (heldIndex keys K same once) (fun i=>PMF.pure (D.rows (s.values i)))
      μ.map (packetOfRows K)=report A s ∧
        ∀z∈μ.support,∃a:ReportArrays (packetOfRows K z),a.table=tableOfRows keys K same z := by
  intro A D s keys same once
  apply physical_reports A s keys same once (fun state=>PMF.pure (D.rows state))
  · intro state;rw [PMF.pure_map];exact D.observation state
  · intro state r h;have eq: r=D.rows state:=(PMF.mem_support_pure_iff _ _).mp h
    exact eq ▸ D.unique state

end MatchingPTAS.CausalCall
