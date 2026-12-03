import MatchingPTAS.ResourceSerialPosition
import MatchingPTAS.ResourceSerialJobScan

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def stageRows {n w} (es : List (Edge n)) (D K C l : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) :=
  let jobs:=fun j=>jobScan (position es D K C l j pol test rate) (es.length^j) le_rfl (empty w) 0
  (∑j∈Finset.range (D+1),signed (jobs j).result,∑j∈Finset.range (D+1),(jobs j).gates)

theorem stage_rows (P : Polynomial ℚ) (K C : ℕ) :
    ∃A : ℕ,0<A ∧ ∀ {n w} (es : List (Edge n)) (D l H : ℕ) (pol : ℕ→ℚ)
      (test : Finset (Edge n)→WithGates Bool) (rate : Word w)
      (_tab : ∀j≤D,pol j=P.eval (j:ℚ)) (_cb : ∀S,S.card≤D→(test S).gates≤H)
      (_constants : ∀r∈tableLeaves pol D,bounded l (wire (.lit r)))
      (_positive : 1≤val rate) (_rows : es.length<2^w) (_space : (es.length+1)^D*(A*(val rate)^D)<2^w),
      let out:=stageRows es D K C l pol test rate
      out.1=stageCounter es.get (tableCoeff pol (fun s=>if (test s).result then 1 else 0) K) D C 1 (val rate) ∧
      out.2≤(D+1)*((es.length+1)^D*(positionGates es.length D l H w D+5*w)) := by
  obtain ⟨a,base⟩:=term_palette P K C
  let A:=a+1
  refine ⟨A,Nat.succ_pos a,?_⟩
  intro n w es D l H pol test rate tab cb constants positive rows space out
  let m:=es.length
  let mag:=A*(val rate)^D
  let co:=tableCoeff pol (fun s=>if (test s).result then 1 else 0) K
  have palette (S : Finset (Edge n)) (h:S.card≤D) : (encoded C (co S)).natAbs≤A:=(base pol _ tab S h).trans (Nat.le_succ _)
  have posM : 0<mag:=Nat.mul_pos (Nat.succ_pos a) (Nat.pow_pos (by omega))
  have pay : mag<2^w:=(Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))).trans_lt space
  have heap : (m+1)^D<2^w:=(Nat.le_mul_of_pos_right _ posM).trans_lt space
  have addr (j : ℕ) (h:j≤D) : m^j≤(m+1)^D:=(Nat.pow_le_pow_left (Nat.le_succ _) j).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h)
  let jobs:=fun j=>jobScan (position es D K C l j pol test rate) (m^j) le_rfl (empty w) 0
  have stage (j : ℕ) (h:j≤D) :
      signed (jobs j).result=patternScan m j (fun s=>numerator 1 (val rate) D j (encoded C (co (s.image es.get)))) ∧
      (jobs j).gates≤(m+1)^D*(positionGates m D l H w D+5*w) := by
    let f:=fun z : Fin (m^j)=>let xs:=finFunctionFinEquiv.symm z
                              if StrictMono xs then numerator 1 (val rate) D j (encoded C (co ((tupleSet xs).image es.get))) else 0
    have checks (z : Fin (m^j)):=position_spec es D K C l H A j pol test rate z h rows
      (z.isLt.trans_le ((addr j h).trans heap.le)) positive cb palette constants pay
    have gc : positionGates m D l H w j≤positionGates m D l H w D:=by simp only [positionGates,termGates];gcongr
    obtain ⟨v,c⟩:=job_sum (position es D K C l j pol test rate) f mag (positionGates m D l H w D)
      (fun z=>(checks z).1) (fun z=>(checks z).2.2.trans gc)
      (fun z=>by rw [←show termValue (position es D K C l j pol test rate z).result=f z from (checks z).1];exact (checks z).2.1)
      ((Nat.mul_le_mul_right _ (addr j h)).trans_lt space)
    exact ⟨v,c.trans (Nat.mul_le_mul_right _ (addr j h))⟩
  constructor
  · unfold stageCounter;exact Finset.sum_congr rfl (fun j hj=>(stage j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1)
  · calc
      _≤∑ _j∈Finset.range (D+1),(m+1)^D*(positionGates m D l H w D+5*w):=
        Finset.sum_le_sum (fun j hj=>(stage j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2)
      _=_:=by simp [m]

end MatchingPTAS.Resources.Serial
