import MatchingPTAS.ResourceSerialAddressedScore
import MatchingPTAS.ResourceSerialQuotaRate
import MatchingPTAS.ResourceSerialIncrement

namespace MatchingPTAS.Resources.Serial
open CausalCall

def rawClockBits (s M T v:ℕ):=(2*(s+s*(T+1)*M+1)+1)*v

/-- The raw increment compiler's dyadic word, saved for the replay
coin and the local-score multiplier. The original increment and this
tap share the same geometric power and division jobs. -/
def incrementAndClock {k} (gs:Fin k→Geometry) {s M} (T v:ℕ) (data:GeometryData gs s M) (j:Fin k) (i:ℕ) :=
  let g:=stageFields gs T v data j i;let d:=rawClockBits s M T v
  let inc:=packScale d (data.numerator j) g.result.1.1 g.result.1.2 (fromNat d 1) 1
  WithGates.mk (inc.result,resizeWord d g.result.2) (g.gates+inc.gates)

theorem raw_clock {k} (gs:Fin k→Geometry) {s M} (T v:ℕ) (data:GeometryData gs s M)
    (st:∀j,(gs j).stages≤T*v) (pos:0<v) (j:Fin k) (i:ℕ) :
    let job:=incrementAndClock gs T v data j i
    job.gates=(computedIncrement gs T v data j i).gates ∧ job.result.1=(computedIncrement gs T v data j i).result ∧
      val job.result.2=(gs j).inverseRate i:=by
  intro job
  have clock:= (scheduled_stage gs s M T v data st pos j i).2.2.1
  change val (stageFields gs T v data j i).result.2=(gs j).inverseRate i at clock
  have ok:(gs j).inverseRate i<2^(rawClockBits s M T v):=by
    apply (rate_exponent gs s M T v pos data st j i).2.trans_lt
    apply Nat.pow_lt_pow_right (by decide);unfold rawClockBits
    apply Nat.mul_lt_mul_of_pos_right _ pos
    omega
  exact ⟨rfl,rfl,(resize_word _ _ (clock.symm ▸ ok)).trans clock⟩

noncomputable def replayRateWords {k} (gs:Fin k→Geometry) {s M} (T v:ℕ) (data:GeometryData gs s M)
    (g:Fin k) (i:ℕ) :=
  let selected:=readPublic (gs g).stages i (fun i=>(incrementAndClock gs T v data g i).result.2)
  let fraction:=quotaRateWord selected.result false
  WithGates.mk fraction.result (selected.gates+fraction.gates)

theorem replay_rate_words {O I W n cap} {τ:ℚ} (a:ProgramRecipe O I W τ) (unit:Record n→ℕ) {s M} (T v:ℕ)
    (data:GeometryData a.spec s M) (st:∀j,(a.spec j).stages≤T*v) (pos:0<v) (g:Fin a.K) (i:ℕ) :
    let p:=clippedChance ((a.code (cap:=cap) unit).referenceRate g i);let d:=rawClockBits s M T v
    let job:=replayRateWords a.spec T v data g i
    val job.result.1=p.num.toNat ∧ val job.result.2=p.den ∧ job.gates≤8*(T*v+1)*d+12*d:=by
  intro p d job
  let gs:=a.spec
  let selected:=readPublic (gs g).stages i (fun i=>(incrementAndClock gs T v data g i).result.2)
  obtain ⟨raw,work⟩:=read_public (gs g).stages i (fun i=>(incrementAndClock gs T v data g i).result.2)
  have num:val selected.result=(gs g).inverseRate i:=
    (congrArg val raw).trans <| (raw_clock gs T v data st pos g _).2.2.trans (inverse_clamp (gs g) i)
  have positive:0<val selected.result:=num ▸ (rate_exponent gs s M T v pos data st g i).1
  obtain ⟨n,dv,bill⟩:=quota_rate_word selected.result false positive
  have cost:selected.gates≤8*(T*v+1)*d:=work.trans (by gcongr;exact st g)
  change val (quotaRateWord selected.result false).result.1=_ ∧ val (quotaRateWord selected.result false).result.2=_ ∧
    selected.gates+(quotaRateWord selected.result false).gates≤_
  have actual : p=clippedChance (1/((gs g).inverseRate i:ℚ)):=rfl
  rw [actual,bill];refine ⟨?_,?_,Nat.add_le_add_right cost _⟩
  · simpa only [Bool.false_eq_true,ite_false,num] using n
  · simpa only [Bool.false_eq_true,ite_false,num] using dv

end MatchingPTAS.Resources.Serial
