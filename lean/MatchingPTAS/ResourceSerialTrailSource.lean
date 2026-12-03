import MatchingPTAS.ResourceSerialPaidPass
import MatchingPTAS.ResourceProvenance

namespace MatchingPTAS.Resources.Serial

theorem draw_witness (a d U t : ℕ) (xs : Fin t→Fin U) (b : Bool) (hit : draw a d U t xs=some b) :
    ∃v:Fin U,v.val<d ∧ decide (v.val<a)=b := by
  induction t with
  | zero=>simp [draw] at hit
  | succ t ih=>
    by_cases h : (xs 0).val<d
    · exact ⟨xs 0,h,by simpa [draw,h] using hit⟩
    · exact ih _ (by simpa only [draw,h,if_false] using hit)

private theorem possible_coin (a d : ℕ) (ha : a≤d) (hd : 0<d)
    (v : ℕ) (le : v<d) : decide (v<a)∈(coin ((a:ℚ)/d)).support := by
  let p:ℚ:=(a:ℚ)/d
  have pd : (0:ℚ)<d:=by exact_mod_cast hd
  have pos : 0≤p:=div_nonneg (by positivity) pd.le
  have one : p≤1:=(div_le_one pd).mpr (by exact_mod_cast ha)
  have clip : clippedChance p=p:=by simp [clippedChance,pos,one]
  let q : NNReal:=⟨(clippedChance p:ℝ),by rw [clip];exact_mod_cast pos⟩
  have bound : q≤1:=by apply NNReal.coe_le_coe.mp;change (clippedChance p:ℝ)≤1;rw [clip];exact_mod_cast one
  change decide (v<a)∈(PMF.bernoulli q bound).support
  rw [PMF.mem_support_iff,PMF.bernoulli_apply]
  by_cases h:v<a
  · simp only [h,decide_true,if_true]
    have ap:0<a:=by omega
    have pp:0<p:=div_pos (by exact_mod_cast ap) pd
    have qt:0<q:=by apply NNReal.coe_lt_coe.mp;change (0:ℝ)<(clippedChance p:ℝ);rw [clip];exact_mod_cast pp
    exact_mod_cast ne_of_gt qt
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
    have ad : a<d:=by omega
    have pp : p<1:=(div_lt_one pd).mpr (by exact_mod_cast ad)
    have qt : q<1:=by apply NNReal.coe_lt_coe.mp;change (clippedChance p:ℝ)<1;rw [clip];exact_mod_cast pp
    exact_mod_cast ne_of_gt (tsub_pos_of_lt qt)

theorem trail_supported {A : Type} {N t} (x : CoinPlan A N) (tape : WordTape t) (i : ℕ) (a : A)
    (hit : (trail x tape i).out=some a) : a∈x.law.support := by
  induction x generalizing i with
  | done b=>have eq : b=a:=by simpa [trail] using hit
            simp [CoinPlan.law,eq]
  | request num den ha hd next ih=>
    simp only [trail] at hit
    cases t':draw num den (2^wordBits den) t (tape i (wordBits den)) with
    | none=>simp [t'] at hit
    | some b=>
      rw [t'] at hit
      obtain ⟨v,le,h⟩:=draw_witness _ _ _ _ _ _ t'
      apply (PMF.mem_support_bind_iff ..).mpr
      exact ⟨b,h ▸ possible_coin _ _ ha hd v.val le,ih b _ hit⟩

variable {n k cap b r : ℕ}
theorem step_source (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (P : Record n→Prop) (o : Operation n k) (s z : Option (Frame n k cap b)) (tape : WordTape r) (i : ℕ)
    (old : FrameInvariant P guard s) (valid : ∀w x,o=.arrival w x→P x)
    (hit : (trail (frameAction code guard o s) tape i).out=some z) : FrameInvariant P guard z := by
  let colors:=PMF.pure (Vector.replicate b (∅:Finset (Fin n)))
  have supp:=trail_supported _ tape i z hit
  rw [frameAction_law code guard colors] at supp
  have pass (f : Frame n k cap b) (h : AllRows P f) : FrameInvariant P guard (if guard f then some f else none):=by
    split;exact ⟨by assumption,h⟩;trivial
  cases s with
  | none=>
    cases o <;> obtain rfl:=(PMF.mem_support_pure_iff _ _).mp supp <;> trivial
  | some s=>
    cases o with
    | boundary w=>
      obtain ⟨now,hn,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp supp
      exact pass _ (entry_rows code w s old.2 now hn)
    | arrival w x=>
      obtain ⟨now,hn,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp supp
      obtain ⟨votes,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hn
      exact pass _ (arrival_rows code w s old.2 votes x (valid w x rfl))

end MatchingPTAS.Resources.Serial
