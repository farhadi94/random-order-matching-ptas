import MatchingPTAS.ResourceFairSerial
import MatchingPTAS.ResourceSerialPaidPass

/-! Append one deterministic zero word for the legality fallback. This
analysis tape visits exactly the same sequence of nodes, including after
the original retry bound is exhausted. The extra word consumes no random
bits. Its comparison gate cost is included in fair_serial. -/
namespace MatchingPTAS.Resources.Serial
variable {A : Type} {t N w : ℕ}

def appendZero (w : ℕ) : (t : ℕ)→(Fin t→Fin (2^w))→Fin (t+1)→Fin (2^w)
  | 0,_=>fun _=>⟨0,Nat.two_pow_pos _⟩
  | t+1,z=>Fin.cases (z 0) (appendZero w t fun j=>z j.succ)

def repaired (bits : WordTape t) : WordTape (t+1) :=fun i u=>appendZero u t (bits i u)

theorem draw_appended (a d : ℕ) (positive : 0<d) (z : Fin t→Fin (2^w)) :
    draw a d (2^w) (t+1) (appendZero w t z)=some ((draw a d (2^w) t z).getD (decide (0<a))) := by
  induction t with
  | zero=>simp [draw,appendZero,positive] <;> exact decide_eq_decide.mpr Iff.rfl
  | succ t ih=>
    simp only [appendZero,draw,Fin.cases_zero,Fin.cases_succ]
    by_cases take:(z 0).val<d
    · simp only [take,if_true,Option.getD_some,Option.some.injEq];exact decide_eq_decide.mpr Iff.rfl
    · simp only [take,if_false]
      have h:=ih (fun j=>z j.succ)
      simp only [draw] at h
      by_cases paid:0<a <;> by_cases accept:(appendZero w t (fun j=>z j.succ) 0).val<d
        <;> simp [paid,accept] at h ⊢ <;> first | exact h | simpa [Bool.eq_iff_iff] using h

def fairNext {A : Type} {N t : ℕ} (tree : CoinPlan A N) (bits : WordTape t) (i : ℕ) : ℕ :=
  match tree with
  | .done _=>i
  | .request a d _ _ f=>fairNext (f (CoinPlan.fairAnswer a d t (bits i (wordBits d)))) bits (i+1)

theorem repair_path (tree : CoinPlan A N) (bits : WordTape t) (i : ℕ) :
    trail tree (repaired bits) i=⟨some (fairPath tree bits i),fairNext tree bits i⟩ := by
  induction tree generalizing i with
  | done=>rfl
  | request a d ha hd f ih=>
    simp only [trail,repaired,draw_appended a d hd,fairPath,fairNext]
    exact ih _ _

theorem repaired_paid {n k cap b c} (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (xs : List (Record n)) (bits : WordTape t)
    (admin : Option (Frame n k cap b)→Operation n k→ℕ) (endbill : Frame n k cap b→ℕ)
    (arrival boundary eof coeff : ℕ) (cost : ∀s o,admin s o≤o.cost arrival boundary)
    (finish : ∀s,endbill s≤eof) (width : (physicalTree code guard colors ss xs).widthBound coeff) :
    let tree:=physicalTree code guard colors ss xs
    let replay:=paidPhysical code guard colors ss xs (repaired bits) admin endbill
    let coins:=fairSerial tree bits 0 0
    replay.1=⟨some coins.result,fairNext tree bits 0⟩ ∧
    coins.gates+replay.2≤treeBudget xs.length ss.length k cap c*((t+1)*(2*(6*(coeff+1)+1)))+
      (xs.length*arrival+ss.length*boundary+eof) := by
  intro tree replay coins
  obtain ⟨outputs,numeric⟩:=paid_pass code guard colors ss xs (repaired bits) admin endbill arrival boundary eof cost finish
  obtain ⟨path,work⟩:=fair_serial tree bits 0 0 coeff width
  refine ⟨outputs.trans ((repair_path tree bits 0).trans (by rw [path])),Nat.add_le_add (by simpa using work) numeric⟩

end MatchingPTAS.Resources.Serial
