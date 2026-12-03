import MatchingPTAS.WeightBlockAssembly
import MatchingPTAS.WeightLabelInterface

/-! The weighted reduction is one random-order machine with a finite bank of
bounded-weight copies. The sole extra observation on each bounded machine is
the finite set of labeled archive records selected at termination. -/
namespace MatchingPTAS.WeightBlocks
open Finset WeightSparseBank UnknownLength
variable {n b : ℕ}

structure Packet (b n : ℕ) where
  keys : Finset (Key b)
  labels : keys → Finset (Record n)

def lookup (u : Packet b n) (k : Key b) : Finset (Record n) :=
  if h : k ∈ u.keys then u.labels ⟨k,h⟩ else ∅

noncomputable def step (A : Labeled n) (k : Key b) (x : A.core.State) (r : Record n) :=
  A.core.step x (reweight b k.1 k.2 r)

noncomputable def report (A : Labeled n) (s : State (Key b) A.core.State) : PMF (Packet b n) :=
  (drawOn s.layout.keys (fun i => A.finish (s.values i))).map (fun u => ⟨s.layout.keys,u⟩)

noncomputable def reports (A : Labeled n) (q : List (Record n)) : PMF (Packet b n) :=
  (run (rules n b) A.core.start (step A) q).bind (report A)

theorem full_kernel (A : Labeled n) (q : List (Record n)) (k : Key b) (hk : k ∈ (shape (rules n b) q).keys) :
    (reports A q).map (fun t => lookup t k)=
      labeledKernel A ((q.filter (fun x => accepts b k.1 k.2 x.weight)).map (reweight b k.1 k.2)) := by
  classical
  let r := rules n b
  let init := A.core.start
  let act := step (b:=b) A
  have obs (s : State (Key b) A.core.State) (hs : s ∈ (run r init act q).support) :
      (report A s).map (fun u => lookup u k)=(locate init s.layout.keys s.values k).bind A.finish := by
    have mem : k ∈ s.layout.keys := shape_law r init act q s hs ▸ hk
    let i : s.layout.keys := ⟨k,mem⟩
    unfold report
    rw [PMF.map_comp]
    change (drawOn s.layout.keys (fun j => A.finish (s.values j))).map
      (fun u => if h : k ∈ s.layout.keys then u ⟨k,h⟩ else ∅)=_
    simp only [dif_pos mem,locate,PMF.pure_bind]
    exact (drawOn_coord _ (fun j => A.finish (s.values j)) i PMF.pure).trans (PMF.bind_pure _)
  unfold reports
  rw [PMF.map_bind]
  have mapEq := on_support_public (run r init act q) _ _ obs
  rw [mapEq,←PMF.bind_bind]
  have enabled := ((live_spec q k).mp hk).1
  rw [full_subsequence r init act q k enabled]
  unfold readKey labeledKernel OnePass.read
  congr 1
  rw [List.foldl_map]
  have same (x : Record n) : decide (k ∈ r.hits x)=accepts b k.1 k.2 x.weight := by
    apply Bool.eq_iff_iff.mpr
    change decide (k ∈ hits b x)=true ↔ _
    simpa only [decide_eq_true_eq] using mem_hits x k
  simp [same,step,act,init]

noncomputable def render (hb : 1 < b) (p : Packet b n) : Finset (Edge n) :=
  finishOffered hb p.keys (lookup p)

noncomputable def machine (b : ℕ) (hb : 1 < b) (A : Labeled n) : OnePass n where
  State := State (Key b) A.core.State
  start := PMF.pure start
  step := advance (rules n b) A.core.start (step A)
  finish := fun s => (report A s).map (render hb)

noncomputable def packets (G : GraphInput n) (b : ℕ) (A : Labeled n) :=
  G.uniformOrder.bind (reports (b:=b) A)

theorem machine_output (G : GraphInput n) (hb : 1 < b) (A : Labeled n) :
    (machine b hb A).output G=(packets G b A).map (render hb) := by
  unfold OnePass.output packets reports
  simp only [PMF.map_bind]
  rfl

theorem packet_keys (G : GraphInput n) (A : Labeled n) :
    ∀ p ∈ (packets G b A).support, p.keys=live G b := by
  intro p hp
  obtain ⟨q,hq,hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨s,hs,hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨u,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  exact (congrArg Layout.keys (shape_law _ _ _ q s hs)).trans (keys_eq G q ((G.mem_orders q).mpr ((G.uniformOrder_support q).mp hq)))

end MatchingPTAS.WeightBlocks
