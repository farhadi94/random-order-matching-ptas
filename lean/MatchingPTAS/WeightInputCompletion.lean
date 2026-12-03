import MatchingPTAS.WeightInputMeter
import MatchingPTAS.WeightEncodedInput

/-! Combine the decoder with the very state returned by the last word
transition. Work accumulates over the run; the decoder must fit beside
the final stored state. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources Resources.Serial

def finishInput {n : ℕ} (A : OnePass n) (v : ℕ) (init : PMF (MeteredChild A.State))
    (advance : A.State → Record n → PMF (MeteredChild A.State))
    (finish : A.State → MeteredChild (Finset (Edge n))) (xs : List (InputFraction n)) :=
  (inputRead A v init advance xs).map (fun s=>followChild s (finish s.value))

theorem finish_input_resources {n : ℕ} (A : OnePass n) (v : ℕ) (init : PMF (MeteredChild A.State))
    (advance : A.State → Record n → PMF (MeteredChild A.State))
    (finish : A.State → MeteredChild (Finset (Edge n))) (xs : List (InputFraction n))
    (S W P eofWork eofPeak : ℕ)
    (law : (inputRead A v init advance xs).map MeteredChild.value=A.read A.start (xs.map InputFraction.record))
    (paid : childLimit (inputRead A v init advance xs) S W P)
    (last : ∀s∈(A.read A.start (xs.map InputFraction.record)).support,
      (finish s).work≤eofWork ∧ (finish s).peak≤eofPeak) :
    let p:=finishInput A v init advance finish xs
    p.map MeteredChild.value=(A.read A.start (xs.map InputFraction.record)).map (fun s=>(finish s).value) ∧
    ∀z∈p.support,z.work≤W+eofWork ∧ z.peak≤max P (S+eofPeak) := by
  intro p
  constructor
  · rw [←law,PMF.map_comp]
    change ((inputRead A v init advance xs).map _).map MeteredChild.value=_
    rw [PMF.map_comp];rfl
  · intro z hz
    obtain ⟨s,hs,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
    have reached : s.value∈(A.read A.start (xs.map InputFraction.record)).support:=by
      rw [←law];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩
    obtain ⟨st,w,pk⟩:=paid s hs
    obtain ⟨wt,pt⟩:=last s.value reached
    exact ⟨Nat.add_le_add w wt,max_le_max pk (Nat.add_le_add st pt)⟩

def uniformInputRun {n : ℕ} (G : GraphInput n) (encode : Record n → InputFraction n)
    (run : List (InputFraction n) → PMF (MeteredChild (Finset (Edge n)))) :=
  G.uniformOrder.bind (fun xs=>run (xs.map encode))

theorem uniform_input_run {n : ℕ} (G : GraphInput n) (encode : Record n → InputFraction n)
    (run : List (InputFraction n) → PMF (MeteredChild (Finset (Edge n)))) (A : OnePass n)
    (work peak : ℕ) (once : ∀xs∈G.uniformOrder.support,
      (run (xs.map encode)).map MeteredChild.value=(A.read A.start xs).bind A.finish ∧
      ∀z∈(run (xs.map encode)).support,z.work≤work ∧ z.peak≤peak) :
    let p:=uniformInputRun G encode run
    p.map MeteredChild.value=A.output G ∧ ∀z∈p.support,z.work≤work ∧ z.peak≤peak := by
  intro p
  constructor
  · dsimp only [p,uniformInputRun,OnePass.output]
    rw [PMF.map_bind]
    apply WeightSparseBank.on_support_public
    intro xs hx;exact (once xs hx).1
  · intro z hz
    obtain ⟨xs,hx,hz⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
    exact (once xs hx).2 z hz

end MatchingPTAS.WeightBlocks
