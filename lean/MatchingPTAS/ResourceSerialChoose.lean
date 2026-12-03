import MatchingPTAS.ResourceSerialWide
import MatchingPTAS.ResourceSerialWeightSum
/-! # Comparing and selecting completed copies by their exact original weight
The running winner and the next candidate may have different denominators
and bit widths. Cross multiplication uses two fixed-width registers per
product and a single comparison. -/
namespace MatchingPTAS.Resources.Serial

def atMost (p q : Fraction) : WithGates Bool :=
  let a:=multiply p.num q.den
  let b:=multiply p.den q.num
  let c:=difference b.result a.result
  ⟨c.result.2,a.gates+b.gates+c.gates⟩

theorem compare_fraction (p q : Fraction) (hp : 0<val p.den) (hq : 0<val q.den) :
    (atMost p q).result=decide (p.value≤q.value) ∧
    (atMost p q).gates≤(20*q.width+6)*(p.width+q.width) := by
  obtain ⟨a,ac⟩:=long_product p.num q.den
  obtain ⟨b,bc⟩:=long_product p.den q.num
  obtain ⟨cmp,_,cost⟩:=difference_spec (multiply p.den q.num).result (multiply p.num q.den).result
  have iff : val p.num*val q.den≤val p.den*val q.num ↔ p.value≤q.value:=by
    unfold Fraction.value;rw [div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hq)]
    rw [mul_comm (val p.den)];exact_mod_cast Iff.rfl
  constructor
  · apply Bool.eq_iff_iff.mpr;change (difference _ _).result.2=true ↔ _
    rw [cmp,a,b,iff];simp
  · simp only [atMost,cost];nlinarith only [ac,bc]

theorem sum_den_positive {B} (rs : List (Word B × Word B)) (x : Fraction) (spent : ℕ)
    (pd : 0<val x.den) (valid : ∀r∈rs,0<val r.2) :
    0<val (sumWeights rs x spent).result.den := by
  induction rs generalizing x spent with
  | nil=>exact pd
  | cons r rs ih=>
    apply ih _ _ (extend_ratio x r pd (valid _ (List.mem_cons_self ..))).2.1
    intro t ht;exact valid _ (List.mem_cons_of_mem _ ht)

def assess {n} (B : ℕ) (rs : List (Record n)) :=
  sumWeights (rs.map (encodeWeight B)) zeroRatio 0

def trueWeight {n} (rs : List (Record n)) : ℚ := (rs.map Record.weight).sum

structure Completed (α : Type) where
  answer : α
  score : Fraction

def bestSoFar {n} (B : ℕ) : List (List (Record n))→Completed (List (Record n))→ℕ→WithGates (Completed (List (Record n)))
  | [],best,spent=>⟨best,spent⟩
  | r::rs,best,spent=>
    let f:=assess B r
    let use:=atMost best.score f.result
    bestSoFar B rs (if use.result then ⟨r,f.result⟩ else best) (spent+f.gates+use.gates)

/-- One term accounts for computing each candidate's unreduced score, and
one for the exact comparison with the incumbent. The statement is list
based and applies to arbitrary block, length or amplification portfolios. -/
theorem portfolio {n} (B m : ℕ) (copies : List (List (Record n)))
    (valid : ∀xs∈copies,xs.length≤m ∧ ∀r∈xs,r.weight.num.natAbs<2^B ∧ r.weight.den<2^B) :
    let start : Completed (List (Record n)):=⟨[],zeroRatio⟩
    let winner:=bestSoFar B copies start 0
    let width:=1+m*(B+1)
    (winner.result.answer=[] ∨ winner.result.answer∈copies) ∧
    (∀xs∈copies,trueWeight xs≤trueWeight winner.result.answer) ∧
    winner.result.score.value=trueWeight winner.result.answer ∧
    winner.result.score.width≤width ∧
    winner.gates≤copies.length*(m*((15*B+5)*width)+(20*width+6)*(width+width)) := by
  intro start winner W
  let budget:=m*((15*B+5)*W)+(20*W+6)*(W+W)
  have run (cs : List (List (Record n))) (best : Completed (List (Record n))) (spent : ℕ)
      (good : ∀xs∈cs,xs.length≤m ∧ ∀r∈xs,r.weight.num.natAbs<2^B ∧ r.weight.den<2^B)
      (positive : 0<val best.score.den) (sem : best.score.value=trueWeight best.answer) (size : best.score.width≤W) :
      let endp:=bestSoFar B cs best spent
      (endp.result.answer=best.answer ∨ endp.result.answer∈cs) ∧
      (∀x,x=best.answer ∨ x∈cs→trueWeight x≤trueWeight endp.result.answer) ∧
      endp.result.score.value=trueWeight endp.result.answer ∧ endp.result.score.width≤W ∧
      endp.gates≤spent+cs.length*budget := by
    induction cs generalizing best spent with
    | nil=>simp [bestSoFar,sem,size]
    | cons r cs ih=>
      obtain ⟨len,fit⟩:=good _ (List.mem_cons_self ..)
      let f:=assess B r
      let pick:=atMost best.score f.result
      let chosen:=if pick.result then Completed.mk r f.result else best
      obtain ⟨value,width,gates⟩:=original_weight_sum B r fit
      change f.result.value=trueWeight r at value;change f.result.width=_ at width
      have den : 0<val f.result.den:=by
        apply sum_den_positive _ _ _ (by decide)
        intro a ha;rcases List.mem_map.mp ha with ⟨x,hx,rfl⟩
        simpa [encodeWeight,fromNat_val _ _ (fit x hx).2] using x.weight.den_pos
      obtain ⟨choose,comparisons⟩:=compare_fraction best.score f.result positive den
      change pick.result=_ at choose;change pick.gates≤_ at comparisons
      have fsmall : f.result.width≤W:=by rw [width];dsimp [W];gcongr
      have paid : f.gates+pick.gates≤budget:=by
        change f.gates≤_ at gates;dsimp [budget]
        apply Nat.add_le_add (gates.trans (by dsimp [W];gcongr)) (comparisons.trans (by gcongr))
      rw [sem,value] at choose
      have chooseFacts : 0<val chosen.score.den ∧ chosen.score.value=trueWeight chosen.answer ∧ chosen.score.width≤W ∧
          (chosen=best ∨ chosen=⟨r,f.result⟩) ∧ trueWeight best.answer≤trueWeight chosen.answer ∧ trueWeight r≤trueWeight chosen.answer := by
        by_cases h:trueWeight best.answer≤trueWeight r
        · have yes : pick.result=true:=choose.trans (decide_eq_true h)
          have out : chosen=⟨r,f.result⟩:=by simp [chosen,yes]
          rw [out];exact ⟨den,value,fsmall,.inr rfl,h,le_rfl⟩
        · have no : pick.result=false:=choose.trans (decide_eq_false h)
          have out : chosen=best:=by simp [chosen,no]
          rw [out];exact ⟨positive,sem,size,.inl rfl,le_rfl,le_of_not_ge h⟩
      obtain ⟨pc,vc,wc,old,cb,cr⟩:=chooseFacts
      obtain ⟨origin,dominant,result,wid,cost⟩:=ih chosen (spent+f.gates+pick.gates)
        (fun x hx=>good x (List.mem_cons_of_mem _ hx)) pc vc wc
      change ((bestSoFar B cs chosen _).result.answer=best.answer ∨ _ ) ∧ _
      refine ⟨?_,?_,result,wid,cost.trans ?_⟩
      · rcases origin with e|h; rcases old with a|b
        · exact .inl (e.trans (congrArg Completed.answer a))
        · exact .inr (List.mem_cons.mpr (.inl (e.trans (congrArg Completed.answer b))))
        · exact .inr (List.mem_cons_of_mem _ h)
      · intro x hx;rcases hx with e|h
        · exact (le_of_eq (congrArg trueWeight e)).trans (cb.trans (dominant _ (.inl rfl)))
        · rcases List.mem_cons.mp h with e|h
          · exact (le_of_eq (congrArg trueWeight e)).trans (cr.trans (dominant _ (.inl rfl)))
          · exact dominant _ (.inr h)
      · rw [List.length_cons,Nat.add_mul,one_mul];omega
  obtain ⟨origin,dom,sem,wide,cost⟩:=run copies start 0 valid (by change 0<1;decide) (by simp [start,trueWeight,zeroRatio,Fraction.value]) (by simp [start,zeroRatio,W])
  exact ⟨origin,fun xs hx=>dom xs (.inr hx),sem,wide,by simpa [winner,budget] using cost⟩

end MatchingPTAS.Resources.Serial
