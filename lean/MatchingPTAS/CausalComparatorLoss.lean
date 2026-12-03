import MatchingPTAS.CausalPrefixLaw
import MatchingPTAS.CausalCalendarLength

/-! A fixed maximum-weight matching loses little value in the entire
physical training prefix. The estimate holds unconditionally on guards,
which is necessary when it is reused at successive outer rounds. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength PriceRound CausalCommandPlan
variable {n k cap b : ℕ}

theorem physical_prefix_loss (G : GraphInput n) (w : Edge n→ℕ) (W : ℕ) (hw : 0<W)
    (P : Finset (Edge n)) (sub : P⊆G.edges) (weights : ∀e∈P,w e≤W)
    (ss : List (Window k×Request)) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (obs : Extraction k b) (r τ ℓ : ℝ) (rp : 0≤r) (hτ : 0≤τ)
    (size : (P.card:ℝ)≤r) (optimum : r≤opt G.edges w) (short : 8*W*cost ss≤τ)
    (rank : 8*W*ℓ≤τ*r) :
    ((traceSampleLaw c colors guard ss G obs r).toOuterMeasure
      {u|τ*opt G.edges w<mass w (P∩u.prefixEdges)}).toReal≤Real.exp (-ℓ) := by
  let A:=G.records.filter (fun x=>x.edge∈P)
  have ain : A⊆G.records := filter_subset _ _
  have ca : A.card≤P.card := by
    rw [←card_image_of_injOn ((record_injective G).mono (show (A:Set (Record n))⊆G.records from ain))]
    apply card_le_card;intro e h;obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    exact (mem_filter.mp hx).2
  let L:=⌈τ*r/(W:ℝ)⌉₊
  have wf : (0:ℝ)<W := by exact_mod_cast hw
  have cc : 0≤cost ss := by
    unfold cost;apply List.sum_nonneg
    intro v hv;obtain ⟨z,_,rfl⟩:=List.mem_map.mp hv;exact_mod_cast (requestFraction_unit z.2).1
  have gate : 2*A.card*cost ss+2*ℓ≤L := by
    apply le_trans _ (Nat.le_ceil _)
    apply (le_div_iff₀ wf).mpr
    have count : (A.card:ℝ)≤r := (by exact_mod_cast ca : (A.card:ℝ)≤P.card) |>.trans size
    have h:=mul_le_mul_of_nonneg_right short rp
    have i:=mul_le_mul_of_nonneg_left count (mul_nonneg wf.le cc)
    nlinarith only [h,i,rank,mul_nonneg hτ rp]
  let bad : Set (Finset (Edge n)):={E|τ*opt G.edges w<mass w (P∩E)}
  let pick:=fun u : List (Window k×ℕ)×List (Record n)=>edgeSet (entered u.1 u.2).toFinset
  let powHit:=fun u : List (Window k×ℕ)×List (Record n)=>(2:ℝ)^quotaHits A u.1 u.2
  let event : Set ℝ:={v|(2:ℝ)^L≤v}
  have le : (clockPair G ss).toOuterMeasure (pick ⁻¹' bad)≤(clockPair G ss).toOuterMeasure (powHit ⁻¹' event) := by
    apply PMF.toOuterMeasure_mono
    intro z both
    have inside:=reached_records both.2
    let Y:=(entered z.1 z.2).toFinset
    have left : P∩edgeSet Y⊆edgeSet (Y∩A) := by
      intro e he
      obtain ⟨x,hx,rfl⟩:=mem_image.mp (mem_inter.mp he).2
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨inside hx,(mem_inter.mp he).1⟩⟩,rfl⟩
    have amount : mass w (P∩edgeSet Y)≤(P∩edgeSet Y).card*(W:ℝ) := by
      simpa [mass] using (sum_le_sum (s:=P∩edgeSet Y) (f:=fun e=>(w e:ℝ)) (g:=fun _=>(W:ℝ))
        (fun e he=>by exact_mod_cast weights e (mem_inter.mp he).1))
    have err : τ*opt G.edges w<mass w (P∩edgeSet Y) := both.1
    have small : L≤(P∩edgeSet Y).card := Nat.ceil_le.mpr ((div_le_iff₀ wf).mpr
      ((mul_le_mul_of_nonneg_left optimum hτ).trans ((err.trans_le amount).le)))
    have count:= (small.trans (card_le_card left)).trans Finset.card_image_le
    change (2:ℝ)^L≤(2:ℝ)^quotaHits A z.1 z.2
    exact pow_le_pow_right₀ (by norm_num) (count.trans (entered_hits A z.1 z.2))
  have fin : (clockPair G ss).toOuterMeasure (powHit ⁻¹' event)≠⊤ := by
    rw [PMF.toOuterMeasure_apply];exact (clockPair G ss).tsum_coe_indicator_ne_top _
  have mag:=ENNReal.toReal_mono fin le
  have physical:=congrArg (fun p : PMF (Finset (Edge n))=>(p.toOuterMeasure bad).toReal)
    (actual_prefix G ss c colors guard obs r)
  have coin:=congrArg (fun p : PMF ℝ=>(p.toOuterMeasure event).toReal) (clock_power G A ss)
  simp only [PMF.toOuterMeasure_map_apply] at physical coin
  exact physical.trans_le (mag.trans (coin.symm.trans_le (prefix_lottery_bound G A ss L ℓ gate)))

end MatchingPTAS.CausalCall
