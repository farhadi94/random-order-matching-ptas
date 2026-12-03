import MatchingPTAS.WeightOnlinePrecision

noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength
variable {n : ℕ}

private theorem row_room {b v m:ℕ} {A:Labeled n} {D:ChildArrayDecoder A} (f:ReturnSource D (b^b))
    (reader:JobReader f) (ids:n≤2^v) (s:WordState b A) :
    s.2.length≤(physicalFinish f reader ids m s).peak := by
  have rows:s.2.length≤attributeStored v m s.2.length:=by
    change s.2.length≤(2*v+2*m+1)*s.2.length
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  change s.2.length≤finishBits _ _ _ _ _ _ _ _
  unfold finishBits;omega

namespace StreamingProgram
variable (p:StreamingProgram n)

def runWithFinish (last:ℕ→WordState p.b p.child→MeteredChild (Finset (Edge n))) (xs:List (InputFraction n)) :=
  let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
  bank.2.map (fun s=>followChild s (last bank.1 s.value))

set_option allowUnsafeReducibility true in
attribute [local reducible] keepOriginal orderedMachine

set_option maxHeartbeats 600000 in
theorem observed_finish_receipt (C:ℕ) (last:ℕ→WordState p.b p.child→MeteredChild (Finset (Edge n)))
    (xs:List (InputFraction n)) (B:ℕ) (fit:∀x∈xs,x.width≤B)
    (real:let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
          ∀a∈bank.2.support,let s:=a.value
          let q:=physicalFinish p.source p.finalReader p.ids bank.1 s
          let z:=last bank.1 s
          z.value=q.value ∧ z.work≤q.work+C*(s.2.length+1)*(bank.1+1)^2 ∧ z.peak≤C*(q.peak+bank.1+1)) :
    let run:=p.runWithFinish last xs
    run.map MeteredChild.value=(p.execute B xs).map MeteredChild.value ∧
    ∀z∈run.support,∃f∈(p.execute B xs).support,z.value=f.value ∧
      z.work≤f.work+(C+34)*(xs.length+1+(B+1)^2)*(f.peak+B+1) ∧
      z.peak≤(C+34)*(f.peak+B+1) := by
  intro run
  let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
  let fixed:=readOriginalWords p.base p.resident p.scan p.ids B p.storage p.childReader xs
  let close:=fun price=>physicalFinish p.source p.finalReader p.ids price
  change ∀a∈bank.2.support,(last bank.1 a.value).value=(close bank.1 a.value).value ∧ _ at real
  have finalEq : p.execute B xs=fixed.map (fun f=>followChild f (close B f.value)):=rfl
  have measured:=seen_prefix p.base p.resident p.scan p.ids p.storage p.childReader xs B fit
  change bank.1≤B ∧ bank.2.map MeteredChild.value=fixed.map MeteredChild.value ∧ _ at measured
  obtain ⟨width,_,paths⟩:=measured
  constructor
  · apply Eq.trans _ (p.online_receipt xs B fit).1
    change (bank.2.map (fun s=>followChild s (last bank.1 s.value))).map MeteredChild.value=
      (bank.2.map (fun s=>followChild s (close bank.1 s.value))).map MeteredChild.value
    rw [PMF.map_comp,PMF.map_comp]
    simp only [←PMF.bind_pure_comp]
    apply WeightSparseBank.on_support_public
    intro a ha;exact congrArg PMF.pure (real a ha).1
  · intro z hz
    change z∈(bank.2.map (fun s=>followChild s (last bank.1 s.value))).support at hz
    obtain ⟨a,ha,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨f,hf,old⟩:=paths a ha
    let ref:=close B f.value
    let bill:=followChild f ref
    let Z:=bill.peak+B+1
    have back:LowerPrice (close bank.1 a.value) ref:=by
      rw [old.value]
      exact finish_lower p.source p.finalReader p.ids width f.value
    have evidence:=old.done back
    obtain ⟨eq,work,peak⟩:=real a ha
    change (last bank.1 a.value).work≤(close bank.1 a.value).work+C*(a.value.2.length+1)*(bank.1+1)^2 at work
    change (last bank.1 a.value).peak≤C*((close bank.1 a.value).peak+bank.1+1) at peak
    have oldWork : a.work+(close bank.1 a.value).work≤bill.work+32*(xs.length+1)*Z:=evidence.2.1
    have oldPeak : a.peak≤32*Z:=(le_max_left ..).trans evidence.2.2
    have cap:f.stored+ref.peak≤bill.peak:=le_max_right ..
    have header:bank.1+1≤B+1:=by omega
    have count:a.value.2.length+1≤Z:=by
      have rows:=row_room (m:=B) p.source p.finalReader p.ids f.value
      rw [old.value]
      change f.value.2.length≤ref.peak at rows
      dsimp only [Z];omega
    have scan: C*(a.value.2.length+1)*(bank.1+1)^2≤C*Z*(B+1)^2:=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ count) (Nat.pow_le_pow_left header _)
    refine ⟨bill,?_,eq.trans back.value,?_,?_⟩
    · rw [finalEq]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨f,hf,rfl⟩
    · change a.work+(last bank.1 a.value).work≤bill.work+(C+34)*(xs.length+1+(B+1)^2)*Z
      have extra := Nat.add_le_add_left (work.trans (Nat.add_le_add_left scan _)) a.work
      have sub : 32*(xs.length+1)*Z + C*Z*(B+1)^2 ≤ (C+34)*(xs.length+1+(B+1)^2)*Z := by
        calc
          _ ≤ (C+34)*(xs.length+1)*Z + (C+34)*Z*(B+1)^2 := by gcongr <;> omega
          _ = _ := by ring
      calc
        _ ≤ a.work + ((close bank.1 a.value).work+C*Z*(B+1)^2) := extra
        _ = (a.work+(close bank.1 a.value).work)+C*Z*(B+1)^2 := (Nat.add_assoc ..).symm
        _ ≤ (bill.work+32*(xs.length+1)*Z)+C*Z*(B+1)^2 := Nat.add_le_add_right oldWork _
        _ = bill.work+(32*(xs.length+1)*Z+C*Z*(B+1)^2) := Nat.add_assoc ..
        _ ≤ _ := Nat.add_le_add_left sub _
    · change max a.peak (a.stored+(last bank.1 a.value).peak)≤(C+34)*Z
      have orig : a.stored≤Z:=by have st:=old.stored;dsimp only [Z];omega
      have inside : (close bank.1 a.value).peak+bank.1+1≤Z:=by have pk:=back.peak;dsimp only [Z];omega
      have newPeak:=peak.trans (Nat.mul_le_mul_left C inside)
      have amax:32*Z≤(C+34)*Z:=Nat.mul_le_mul_right _ (by omega)
      exact max_le (oldPeak.trans amax) ((Nat.add_le_add orig newPeak).trans (by
        rw [show (C+34)*Z=C*Z+34*Z by ring];omega))

end StreamingProgram
end MatchingPTAS.WeightBlocks
