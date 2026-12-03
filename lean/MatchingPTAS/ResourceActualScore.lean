import MatchingPTAS.ResourceDriver
import MatchingPTAS.ResourceKnownController

/-! # Installing the finite integer cursor in the physical controller callback -/
namespace MatchingPTAS.Resources
open LocalPatterns SamplingDriver
variable {n : ℕ}

/-- The finite local kernel uses an integer common denominator, bounded clock
parameters and a table lookup at every degree up to its fixed support. -/
structure ScoreKernel where
  radius : ℕ
  support : ℕ
  inner : ℕ
  common : ℕ
  a : ℕ
  d : ℕ
  candidate : ℚ
  increment : ℚ
  polynomialValues : Vector ℚ (support+1)

def ScoreKernel.integerScore (g : ScoreKernel) (v : Fin n) (records : List (Record n))
    (answer : Finset (Edge n)→Bool) : ℚ :=
  let root := fun T=> if answer T then (1:ℚ) else 0
  let lookup := fun j => if h : j<g.support+1 then g.polynomialValues[j] else 0
  let es := (records.map Record.edge).dedup
  let rows := readView es v g.radius
  let numerator := stageCounter rows.get (tableCoeff lookup root g.inner) g.support g.common g.a g.d
  g.increment*(((numerator:ℚ)/((g.common:ℚ)*(g.a:ℚ)^g.support))/g.candidate)

/-- Supply an executable root predicate on a current physical support, and
this program installs the numerical implementation for every stage of every
test. Rounding arithmetic consults only the stored graph/labels. -/
def withScoring {k cap b : ℕ} (code : CopyCode n k cap b) (kernel : Fin k→ℕ→ScoreKernel)
    (answer : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool) : CopyCode n k cap b :=
  {code with score:=fun z c B j i rows v => (kernel j i).integerScore v rows (answer z c B j i rows v)}

/-- A single denominator works for any physical stream, even for oversized
temporary reference degrees, and for all roots in the driver's current window. -/
theorem integerScore_exact (P : Polynomial ℚ) (K : ℕ) :
    ∃C : ℕ,0<C ∧ ∀ {n} (cfg : Config n) (i : ℕ) (v : Fin n) (records : List (Record n))
      (answer : Finset (Edge n)→Bool) (table : Vector ℚ (cfg.support+1))
      (_tab : ∀j : Fin (cfg.support+1),table[j.val]=P.eval (j.val:ℚ)) {a d : ℕ}
      (_pa : 0<a) (_pd : 0<d) (_ad : a≤d) (_rate : cfg.referenceRate i=(a:ℚ)/d)
      (_score : ∀S,cfg.score v S=rawScore P (fun T=>if answer T then 1 else 0) K S^2),
      let program : ScoreKernel := ⟨cfg.radius,cfg.support,K,C,a,d,cfg.candidateRate i,cfg.size i,table⟩
      program.integerScore v records answer=cfg.size i*refEstimate cfg i (records.map Record.edge).toFinset v := by
  obtain ⟨C,A,pC,exact⟩ := driver_counter P K
  refine ⟨C,pC,?_⟩
  intro n cfg i v records answer table tab a d pa pd ad rate score
  let es := (records.map Record.edge).dedup
  have nodup : es.Nodup := List.nodup_dedup _
  have value := exact cfg i v es nodup (fun T=>if answer T then 1 else 0)
      (fun T=>by cases answer T <;> simp) score table tab pa pd ad rate
  apply congrArg (cfg.size i * ·)
  have hs : es.toFinset=(records.map Record.edge).toFinset := by ext e;simp [es]
  simpa only [hs] using value.1

end MatchingPTAS.Resources
