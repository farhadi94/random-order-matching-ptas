import MatchingPTAS.WeightRunningWidthRun
import MatchingPTAS.WeightStreamingProgram

/-! The actual input pass takes no precision parameter. The width of the
largest record seen so far is available both to the online register
allocator and to the final decoder. A fixed-width run is used only for
a pathwise upper bound. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks.StreamingProgram
open UnknownLength Resources Resources.Serial
set_option allowUnsafeReducibility true in
attribute [local reducible] keepOriginal orderedMachine
variable {n:ℕ} (p:StreamingProgram n)

def executeOnline (xs:List (InputFraction n)) : PMF (MeteredChild (Finset (Edge n))) :=
  let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
  bank.2.map (fun s=>followChild s (physicalFinish p.source p.finalReader p.ids bank.1 s.value))

theorem online_receipt (xs:List (InputFraction n)) (B:ℕ) (fit:∀x∈xs,x.width≤B) :
    (p.executeOnline xs).map MeteredChild.value=(p.execute B xs).map MeteredChild.value ∧
    ∀z∈(p.executeOnline xs).support,∃f∈(p.execute B xs).support,z.value=f.value ∧
      z.work≤f.work+32*(xs.length+1)*(f.peak+B+1) ∧ z.peak≤32*(f.peak+B+1) := by
  let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
  let fixed:=readOriginalWords p.base p.resident p.scan p.ids B p.storage p.childReader xs
  let close:=fun price=>physicalFinish p.source p.finalReader p.ids price
  have estimate:=seen_prefix p.base p.resident p.scan p.ids p.storage p.childReader xs B fit
  change bank.1≤B ∧ bank.2.map MeteredChild.value=fixed.map MeteredChild.value ∧ _ at estimate
  obtain ⟨width,same,paths⟩:=estimate
  have realEq : p.executeOnline xs=bank.2.map (fun a=>followChild a (close bank.1 a.value)):=rfl
  have fixedEq : p.execute B xs=fixed.map (fun f=>followChild f (close B f.value)):=rfl
  rw [realEq,fixedEq]
  constructor
  · rw [PMF.map_comp,PMF.map_comp]
    let out:=fun s=>(close B s).value
    change bank.2.map (out ∘ MeteredChild.value)=fixed.map (out ∘ MeteredChild.value)
    rw [←PMF.map_comp,←PMF.map_comp,same]
  · intro z hz
    obtain ⟨a,ha,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨f,hf,old⟩:=paths a ha
    have last:LowerPrice (close bank.1 a.value) (close B f.value):=by
      rw [old.value]
      exact finish_lower p.source p.finalReader p.ids width f.value
    exact ⟨_,(PMF.mem_support_map_iff _ _ _).mpr ⟨f,hf,rfl⟩,old.done last⟩

end MatchingPTAS.WeightBlocks.StreamingProgram
