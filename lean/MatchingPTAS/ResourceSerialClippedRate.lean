import MatchingPTAS.ResourceSerialPrefixRate
import MatchingPTAS.ResourceSerialStageWord
import MatchingPTAS.ResourceSerialVoteRate

namespace MatchingPTAS.Resources.Serial

def clipRate {w} (x : Word w×Word w) :=
  let ge:=difference x.1 x.2
  if ge.result.2 then WithGates.mk (fromNat w 1,fromNat w 1) ge.gates
  else let norm:=normalizeWords x.1 x.2
       WithGates.mk norm.result (ge.gates+norm.gates)

theorem clip_rate {w} (x : Word w×Word w) (pos:0<val x.2) (one:1<2^w) :
    let y:=clipRate x
    let p:=clippedChance (ratioWord x)
    val y.result.1=p.num.toNat ∧ val y.result.2=p.den ∧
      y.gates≤6*w+((2*w+1)*(6*w+w*(6*(w+1)))+2*(w*(6*(w+1)))):=by
  intro y p
  obtain ⟨eq,_,cost⟩:=difference_spec x.1 x.2
  have pd : (0:ℚ)<val x.2:=by exact_mod_cast pos
  have ge:0≤ratioWord x:=div_nonneg (by positivity) pd.le
  by_cases h:val x.2≤val x.1
  · have yes:=eq.mpr h
    have big:1≤ratioWord x:=(le_div_iff₀ pd).mpr (by simpa using (show (val x.2:ℚ)≤val x.1 by exact_mod_cast h))
    have clipped:p=1:=by simp [p,clippedChance,ge,big]
    rw [clipped]
    simp [y,clipRate,yes,fromNat_val _ _ one,cost]
  · have no:(difference x.1 x.2).result.2=false:=Bool.eq_false_iff.mpr (fun y=>h (eq.mp y))
    have little:ratioWord x≤1:=(div_le_one pd).mpr (by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge h)))
    have clipped:p=ratioWord x:=by simp [p,clippedChance,ge,little]
    obtain ⟨e,d,g⟩:=normalize_words x.1 x.2 pos
    have sign:0≤(ratioWord x).num:=Rat.num_nonneg.mpr ge
    have posnum:(ratioWord x).num.natAbs=(ratioWord x).num.toNat:=by omega
    rw [clipped]
    simp only [y,clipRate,no,Bool.false_eq_true,↓reduceIte]
    exact ⟨e.trans posnum,d,Nat.add_le_add cost.le g⟩

def buildVote {w} (inc : ℕ→Word w×Word w) (st s a b : ℕ) :=
  let one:=fromNat w 1
  if s≤a ∧ s≤b then WithGates.mk (one,one) 0
  else
    let xs:=(List.range (min (min s (min a b+1)) st)).map inc
    let values:=sumRates xs (fromNat w 0,one) 0
    let out:=clipRate values.result
    WithGates.mk out.result (values.gates+out.gates)

theorem build_vote {w} (g : Geometry) (s a b l : ℕ) (inc : ℕ→Word w×Word w)
    (word:(l+1)*(g.stages+1)+1≤w)
    (given:∀j,ratioWord (inc j)=g.size j ∧ val (inc j).1≤2^l ∧ 0<val (inc j).2 ∧ val (inc j).2≤2^l) :
    let r:=buildVote inc g.stages s a b
    let p:=voteRate (fun i=>g.prefix (min i g.stages)) s a b
    val r.result.1=p.num.toNat ∧ val r.result.2=p.den ∧
    r.gates≤g.stages*(3*(w*(10*(w+w)))+5*w)+
      (6*w+((2*w+1)*(6*w+w*(6*(w+1)))+2*(w*(6*(w+1))))) := by
  intro r p
  have pos:0<w:=by omega
  have one:1<2^w:=Nat.one_lt_pow (by omega) (by decide)
  by_cases h:s≤a ∧ s≤b
  · simp [r,p,buildVote,voteRate,clippedChance,h,fromNat_val _ _ one]
  · let j:=min (min s (min a b+1)) g.stages
    let xs:=(List.range j).map inc
    let state:=(fromNat w 0,fromNat w 1)
    have len:xs.length=j:=by simp [xs]
    have le:j≤g.stages:=min_le_right ..
    have sz:(l+1)*(0+xs.length)<w:=by rw [len,Nat.zero_add];exact (Nat.mul_le_mul_left (l+1) (le.trans (show g.stages≤g.stages+1 by omega))).trans_lt (show (l+1)*(g.stages+1)<w by omega)
    obtain ⟨sum,pd,work⟩:=sum_rates xs state 0 l 0
      (fun z hz=>by obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz;exact (given i).2)
      (by simp [state,fromNat_val _ _ one,fromNat_val _ _ (Nat.two_pow_pos w)]) sz
    let res:=sumRates xs state 0
    have zero:ratioWord state=0:=by simp [state,ratioWord,fromNat_val _ _ one,fromNat_val _ _ (Nat.two_pow_pos w)]
    have ev: ratioWord res.result=g.prefix j:=by
      rw [show ratioWord res.result=_ from sum,zero,zero_add]
      simp only [xs,List.map_map,Function.comp_def,(given _).1,Geometry.prefix,list_range_sum]
    obtain ⟨out,den,c⟩:=clip_rate res.result pd one
    have nonneg : 0≤ratioWord res.result:=div_nonneg (by positivity) (by positivity)
    have matchRate:p=clippedChance (ratioWord res.result):=by
      dsimp only [p,voteRate];rw [if_neg h,show g.prefix (min (min s (min a b+1)) g.stages)=_ from ev.symm]
      simp [clippedChance,nonneg,le_min (by norm_num : (0:ℚ)≤1) nonneg]
    rw [matchRate]
    simp only [r,buildVote,h,if_false]
    rw [Nat.zero_add,len] at work
    exact ⟨out,den,Nat.add_le_add (work.trans (Nat.mul_le_mul_right _ le)) c⟩

end MatchingPTAS.Resources.Serial
