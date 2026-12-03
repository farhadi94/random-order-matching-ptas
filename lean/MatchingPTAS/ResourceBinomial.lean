import MatchingPTAS.ResourceCoins
import MatchingPTAS.SamplingPatternTail

/-! # Streaming binomial draws using bounded blocks of independent fair words -/
noncomputable section
namespace MatchingPTAS.Resources
open Concentration

/-- Consume at most N blocks of t fresh words. Maintain only the partial number
of successes; abort if any individual rational coin hits its retry limit. -/
def tally (a d U t : ℕ) : (N : ℕ) → (Fin N → Fin t → Fin U) → ℕ → Option ℕ
  | 0, _, k => some k
  | N+1, z, k => match draw a d U t (z 0) with
    | none => none
    | some b => tally a d U t N (fun i => z i.succ) (k+b.toNat)

theorem tally_register (a d U t N k) (z : Fin N → Fin t → Fin U) {s : ℕ}
    (success : tally a d U t N z k = some s) : k ≤ s ∧ s ≤ k+N := by
  induction N generalizing k with
  | zero => simp [tally] at success; omega
  | succ N ih =>
    simp only [tally] at success
    split at success
    · contradiction
    · rename_i b _
      have h := ih _ _ success
      cases b <;> simp at h <;> omega

/-- Nested expectation on the independent uniform word blocks. -/
def blockMean {U : ℕ} [NeZero U] (t : ℕ) : (N : ℕ) → ((Fin N → Fin t → Fin U) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | N+1, f => productMean (fun _ : Fin t => PMF.uniformOfFintype (Fin U)) (fun x =>
      blockMean t N (fun zs => f (Fin.cons x zs)))

private theorem word_const {U : ℕ} [NeZero U] (t : ℕ) (x : ℝ) :
    productMean (fun _ : Fin t => PMF.uniformOfFintype (Fin U)) (fun _ => x) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change oneMean _ (fun _ => productMean _ (fun _ => x)) = x
    simp only [ih,oneMean,PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,
      ENNReal.toReal_natCast,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne U)]

private theorem block_const {U : ℕ} [NeZero U] (t N : ℕ) (x : ℝ) :
    blockMean (U:=U) t N (fun _ => x) = x := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [blockMean,ih,word_const]

/-- Exact-binomial expectation with initial count k, via its Bernoulli recurrence. -/
def binomialMean (p : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0,k,f => f k
  | N+1,k,f => p*binomialMean p N (k+1) f + (1-p)*binomialMean p N k f

theorem binomial_pgf (p x : ℝ) (N k : ℕ) :
    binomialMean p N k (fun j => x^j) = x^k * (1-p+p*x)^N := by
  induction N generalizing k with
  | zero => simp [binomialMean]
  | succ N ih => simp only [binomialMean,ih,pow_succ]; ring

/-- The entire output law equals an exact binomial draw on success; the
timeout probability is 1−(1−q^t)^N and is separately reported. -/
theorem tally_law (a d U : ℕ) [NeZero U] (ha : a≤d) (hd : d≤U) (pos : 0<d)
    (t N k : ℕ) (f : Option ℕ → ℝ) :
    let q := ((U:ℝ)-d)/U
    let s := 1-q^t
    let p := (a:ℝ)/d
    blockMean (U:=U) t N (fun z => f (tally a d U t N z k)) =
      s^N * binomialMean p N k (fun j => f (some j)) + (1-s^N)*f none := by
  let μ := fun _ : Fin t => PMF.uniformOfFintype (Fin U)
  let q := ((U:ℝ)-d)/U
  let s := 1-q^t
  let p := (a:ℝ)/d
  let ideal (N k : ℕ) := binomialMean p N k (fun j => f (some j))
  induction N generalizing k with
  | zero => simp [tally,blockMean,binomialMean]
  | succ N ih =>
    let payoff : Option Bool → ℝ := fun b => match b with
      | none => f none
      | some bit => s^N*ideal N (k+bit.toNat) + (1-s^N)*f none
    have step (x : Fin t → Fin U) :
        blockMean t N (fun z => f (tally a d U t (N+1) (Fin.cons x z) k)) = payoff (draw a d U t x) := by
      cases h : draw a d U t x with
      | none => simp [tally,Fin.cons_zero,h,payoff,block_const]
      | some bit => simpa [tally,Fin.cons_zero,Fin.cons_succ,h,payoff,s,q,ideal,p] using ih (k+bit.toNat)
    change productMean μ (fun x => blockMean _ _ _) = _
    rw [congrArg (productMean μ) (funext step), draw_law a d U ha hd pos t payoff]
    change s*(((a:ℝ)*(s^N*ideal N (k+1)+(1-s^N)*f none) +
      ((d:ℝ)-a)*(s^N*ideal N k+(1-s^N)*f none))/d) + q^t*f none =
      s^(N+1)*(p*ideal N (k+1)+(1-p)*ideal N k) + (1-s^(N+1))*f none
    have ds : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr pos.ne'
    have qs : q^t = 1-s := by dsimp [s]; ring
    rw [qs,pow_succ]; dsimp only [p]; field_simp; ring

private theorem geometric_loss (s : ℝ) (h0 : 0≤s) (h1 : s≤1) (N : ℕ) : 1-s^N ≤ N*(1-s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have b : s^N≤1 := pow_le_one₀ h0 h1
    rw [pow_succ,Nat.cast_succ]; nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h1)]

theorem tally_timeout (a d : ℕ) (ha : a≤d) (hd : 0<d) (t N : ℕ) :
    let U := 2^wordBits d
    blockMean (U:=U) t N (fun z => if tally a d U t N z 0 = none then 1 else 0) ≤ N*(1/2:ℝ)^t := by
  let U := 2^wordBits d
  have hu : 0<U := pow_pos (by decide) _
  let : NeZero U := ⟨hu.ne'⟩
  have ⟨lo,hi⟩ := wordBounds d hd
  let q := ((U:ℝ)-d)/U
  have pU : (0:ℝ)<U := Nat.cast_pos.mpr hu
  have q0 : 0≤q := div_nonneg (sub_nonneg.mpr (by exact_mod_cast lo)) pU.le
  have q1 : q ≤ 1/2 := by
    apply (div_le_iff₀ pU).mpr
    have h : (U:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hi
    linarith
  have fair : q^t ≤ (1/2:ℝ)^t := pow_le_pow_left₀ q0 q1 _
  have qt1 : q^t≤1 := pow_le_one₀ q0 (by linarith)
  have zero (N k) : binomialMean ((a:ℝ)/d) N k (fun _ => 0) = 0 := by
    induction N generalizing k with
    | zero => rfl
    | succ N ih => simp [binomialMean,ih]
  have law := tally_law a d U ha lo hd t N 0 (fun x => if x=none then 1 else 0)
  simp [zero] at law
  change _ ≤ (N:ℝ)*(1/2)^t
  rw [law]
  calc
    _ ≤ (N:ℝ)*(1-(1-q^t)) := geometric_loss _ (by linarith) (by have := pow_nonneg q0 t; linarith) _
    _ = (N:ℝ)*q^t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left fair (Nat.cast_nonneg _)

end MatchingPTAS.Resources
