import MatchingPTAS.ResourceReachable
import MatchingPTAS.ResourceClockSpace

/-! # One space bound for every reachable state of the known-horizon machine -/
namespace MatchingPTAS.Resources
deriving instance DecidableEq for Window

variable {n k cap b B w q : ℕ}

/-- This decoder recovers the exact payload state and public scheduling state
from the bounded fields. The original-record bit bound never enters transitions. -/
def restoreMachine (program : List (Window k×Request))
    (s : CompactPC (program.map Prod.fst) program.length q × Option (CompactFrame n k cap b B w)) :
    ClockPC (Window k) × Option (Frame n k cap b) := (restorePC _ s.1,s.2.map restoreFrame)

theorem reachable_known_encoding (program : List (Window k×Request)) (N : ℕ) (code : CopyCode n k cap b)
    (colors : PMF (Vector (Finset (Fin n)) b)) (xs : List (Record n)) (data : ∀x∈xs,recordBound B x)
    (quotaWidth : N<2^q) :
    let M:=knownCopy code colors (frameGuard w) (drawPlan N program)
    ∀st∈(M.read M.start xs).support,
      ∃v : CompactPC (program.map Prod.fst) program.length q × Option (CompactFrame n k cap b B w),
        restoreMachine program v=st := by
  intro M st hs
  obtain ⟨fr,plan,hp,clock⟩ := reached_layout code colors (drawPlan N program) xs data st hs
  obtain ⟨c,hc⟩ := clock_layout program N plan hp xs.length quotaWidth
  cases h : st.2 with
  | none=>exact ⟨(c,none),Prod.ext (hc.trans clock.symm) (by simpa [restoreMachine] using h.symm)⟩
  | some f=>
    obtain ⟨z,rz⟩ := fr f h
    exact ⟨(c,some z),Prod.ext (hc.trans clock.symm) (by simp [restoreMachine,rz,h])⟩

theorem total_space (n v k cap b B w q P A C Q H Λ : ℕ) (hn : 1≤n) (hΛ : 1≤Λ)
    (ids : v≤Λ) (limit : cap≤A*n*Λ^C) (prec : w≤A*Λ^Q) (plan : P≤H*Λ) (clock : q≤H*Λ) :
    ((q+q+1)+(q+q+1)*P)+(FrameBits n v k cap b B w+1) ≤
      (40*(k+b+1)*(A+1)+3*(H+1)^2)*n*Λ^(C+Q+2)*(B+Λ) := by
  have main := frame_envelope n v k cap b B w A C Q Λ hn hΛ ids limit prec
  let T:=n*Λ^(C+Q)*(B+Λ)
  have base : 1≤T := Nat.mul_pos (Nat.mul_pos hn (Nat.one_le_pow _ _ hΛ)) (show 0<B+Λ by omega)
  have sq : 1≤Λ^2 := Nat.one_le_pow _ _ hΛ
  have capq : q+q+1≤(2*H+1)*Λ := by nlinarith
  have len : P+1≤(H+1)*Λ := by nlinarith
  have sch := Nat.mul_le_mul capq len
  have up1 := Nat.mul_le_mul_right (Λ^2) base
  have A1 := Nat.mul_le_mul_left (3*(H+1)^2) up1
  have A2 := Nat.mul_le_mul_left (40*(k+b+1)*(A+1)*T) sq
  have hr : 40*(k+b+1)*(A+1)*n*Λ^(C+Q)*(B+Λ)=40*(k+b+1)*(A+1)*T := by dsimp [T];ring
  rw [hr] at main
  have eq : (40*(k+b+1)*(A+1)+3*(H+1)^2)*n*Λ^(C+Q+2)*(B+Λ)=
      (40*(k+b+1)*(A+1)+3*(H+1)^2)*T*Λ^2 := by rw [pow_add];dsimp [T];ring
  rw [eq];nlinarith

/-- This is a single injective bit-capacity certificate for all reachable
semantic states. The input command list is public; only the realized quotas
and current position are stored. -/
theorem known_copy_resource (program : List (Window k×Request)) (N : ℕ) (code : CopyCode n k cap b)
    (colors : PMF (Vector (Finset (Fin n)) b))
    (v A C Q H Λ : ℕ) (labels : n≤2^v) (windowCount : program.length≤2^q) (quotaWidth : N<2^q)
    (hn : 1≤n) (hΛ : 1≤Λ) (ids : v≤Λ) (limit : cap≤A*n*Λ^C) (prec : w≤A*Λ^Q)
    (plan : program.length≤H*Λ) (clock : q≤H*Λ) :
    let M:=knownCopy code colors (frameGuard w) (drawPlan N program)
    let Reach:={s : M.State // ∃xs : List (Record n), (∀x∈xs,recordBound B x) ∧ s∈(M.read M.start xs).support}
    ∃bits : ℕ, bits≤(40*(k+b+1)*(A+1)+3*(H+1)^2)*n*Λ^(C+Q+2)*(B+Λ) ∧
      Nonempty (Reach ↪ Fin (2^bits)) := by
  classical
  intro M Reach
  let fmt := (pcCodec (program.map Prod.fst) (by simpa using windowCount) program.length).pair
    ((frameCodec labels k cap b B w).opt)
  have storage := total_space n v k cap b B w q program.length A C Q H Λ hn hΛ ids limit prec plan clock
  have cert (z : Reach) : ∃v : CompactPC (program.map Prod.fst) program.length q × Option (CompactFrame n k cap b B w),restoreMachine program v=z.1 := by
    obtain ⟨xs,mem,live⟩ := z.2
    exact reachable_known_encoding program N code colors xs mem (w:=w) quotaWidth z.1 live
  let pick := fun z : Reach=>(cert z).choose
  refine ⟨_,storage,⟨⟨fun z=>fmt.put (pick z),?_⟩⟩⟩
  intro x y h
  have same := fmt.inj h
  exact Subtype.ext (((cert x).choose_spec).symm.trans
    ((congrArg (restoreMachine program) same).trans (cert y).choose_spec))

end MatchingPTAS.Resources
