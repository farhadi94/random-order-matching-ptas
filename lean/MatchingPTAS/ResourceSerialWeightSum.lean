import MatchingPTAS.ResourceSerialArithmetic
import MatchingPTAS.ResourceSerialCoins
import MatchingPTAS.Model
/-! # Exact addition of original positive rational matching weights
Never multiplying two accumulated denominators avoids exponential precision
growth. An unreduced sum uses only (B+1) further bits per selected record.
The verified long products always put the fresh B-bit record in the short
multiplier position. -/
namespace MatchingPTAS.Resources.Serial

structure Fraction where
  width : ℕ
  num : Word width
  den : Word width

def Fraction.value (x : Fraction) : ℚ := (val x.num:ℚ)/val x.den

def extendRatio (x : Fraction) {B : ℕ} (r : Word B × Word B) : WithGates Fraction :=
  let a:=times x.num r.2
  let b:=times x.den r.1
  let d:=times x.den r.2
  let z:=plus (widen a.result) (widen b.result) false
  ⟨⟨x.width+B+1,z.result.1,widen d.result⟩,a.gates+b.gates+d.gates+z.gates⟩

theorem extend_ratio {B} (x : Fraction) (r : Word B × Word B) (pd : 0<val x.den) (positive : 0<val r.2) :
    (extendRatio x r).result.value=x.value+(val r.1:ℚ)/val r.2 ∧
    0<val (extendRatio x r).result.den ∧
    (extendRatio x r).result.width=x.width+(B+1) ∧
    (extendRatio x r).gates≤(15*B+5)*(x.width+B+1) := by
  obtain ⟨a,ca⟩:=times_spec x.num r.2
  obtain ⟨b,cb⟩:=times_spec x.den r.1
  obtain ⟨d,cd⟩:=times_spec x.den r.2
  let p:=times x.num r.2
  let q:=times x.den r.1
  let s:=times x.den r.2
  have h1:=val_lt p.result
  have h2:=val_lt q.result
  have lim : val (widen p.result)+val (widen q.result)<2^(x.width+B+1):=by rw [widen_val,widen_val,pow_succ];omega
  have sum:=plus_value (widen p.result) (widen q.result) false
  let z:=plus (widen p.result) (widen q.result) false
  change val z.result.1+2^(x.width+B+1)*bit z.result.2=val (widen p.result)+val (widen q.result)+bit false at sum
  have carry : z.result.2=false:=by
    cases h:z.result.2;rfl
    simp [h,bit] at sum;rw [widen_val,widen_val] at lim;omega
  have total : val z.result.1=val p.result+val q.result:=by simpa [carry,bit] using sum
  refine ⟨?_,?_,by simp [extendRatio,Nat.add_assoc],?_⟩
  · change (val z.result.1:ℚ)/val (widen s.result)=(val x.num:ℚ)/val x.den+_
    rw [total,widen_val,show val p.result=_ from a,show val q.result=_ from b,show val s.result=_ from d]
    push_cast;field_simp [Nat.ne_of_gt pd,Nat.ne_of_gt positive] <;> ring
  · change 0<val (widen s.result)
    rw [widen_val,d];exact Nat.mul_pos pd positive
  · simp only [extendRatio,plus_gates];nlinarith only [ca,cb,cd]

def sumWeights {B} : List (Word B × Word B)→Fraction→ℕ→WithGates Fraction
  | [],x,spent=>⟨x,spent⟩
  | r::rs,x,spent=>let y:=extendRatio x r;sumWeights rs y.result (spent+y.gates)

theorem sum_weights {B} (rs : List (Word B × Word B)) (x : Fraction) (spent : ℕ)
    (pd : 0<val x.den) (valid : ∀r∈rs,0<val r.2) :
    (sumWeights rs x spent).result.value=x.value+(rs.map (fun r=>(val r.1:ℚ)/val r.2)).sum ∧
    (sumWeights rs x spent).result.width=x.width+rs.length*(B+1) ∧
    (sumWeights rs x spent).gates≤spent+rs.length*((15*B+5)*(x.width+rs.length*(B+1))) := by
  induction rs generalizing spent x with
  | nil=>simp [sumWeights]
  | cons r rs ih=>
    let y:=extendRatio x r
    obtain ⟨value,pos,width,cost⟩:=extend_ratio x r pd (valid r (List.mem_cons_self ..))
    have exec:=ih y.result (spent+y.gates) pos (fun a ha=>valid a (List.mem_cons_of_mem _ ha))
    obtain ⟨v,w,g⟩:=exec
    change y.result.value=_ at value;change y.result.width=_ at width;change y.gates≤_ at cost
    constructor
    · change (sumWeights rs y.result (spent+y.gates)).result.value=_
      rw [v,value];simp [add_assoc]
    refine ⟨?_,?_⟩
    · change (sumWeights rs y.result (spent+y.gates)).result.width=_
      rw [w,width,List.length_cons];ring
    · change (sumWeights rs y.result (spent+y.gates)).gates≤_
      apply g.trans
      rw [width,List.length_cons]
      let endW:=x.width+(rs.length+1)*(B+1)
      have same : x.width+(B+1)+rs.length*(B+1)=endW:=by dsimp [endW];ring
      have ymin : x.width+B+1≤endW:=by dsimp [endW];rw [Nat.add_mul,one_mul];omega
      have stage:=cost.trans (Nat.mul_le_mul_left _ ymin)
      rw [same];change spent+y.gates+rs.length*((15*B+5)*endW)≤spent+(rs.length+1)*((15*B+5)*endW)
      calc
        _≤spent+((15*B+5)*endW)+rs.length*((15*B+5)*endW):=Nat.add_le_add_right (Nat.add_le_add_left stage spent) _
        _=_:=by ring

def encodeWeight {n} (B : ℕ) (r : Record n) : Word B × Word B :=
  (fromNat B r.weight.num.natAbs,fromNat B r.weight.den)

def zeroRatio : Fraction := ⟨1,zero 1,.bit true .nil⟩

/-- Any returned original-record matching can be passed directly to this
decoder, regardless of the spread of actual weights or of their denominators.
No computation on the stream total length or maximum weight is needed. -/
theorem original_weight_sum {n} (B : ℕ) (rs : List (Record n))
    (fits : ∀r∈rs,r.weight.num.natAbs<2^B ∧ r.weight.den<2^B) :
    let q:=sumWeights (rs.map (encodeWeight B)) zeroRatio 0
    q.result.value=(rs.map Record.weight).sum ∧ q.result.width=1+rs.length*(B+1) ∧
    q.gates≤rs.length*((15*B+5)*(1+rs.length*(B+1))) := by
  intro q
  have valid (r : Record n) (hr:r∈rs) : 0<val (encodeWeight B r).2:=by
    simpa [encodeWeight,fromNat_val _ _ (fits r hr).2] using r.weight.den_pos
  obtain ⟨v,w,g⟩:=sum_weights (rs.map (encodeWeight B)) zeroRatio 0 (by decide)
    (fun a ha=>by rcases List.mem_map.mp ha with ⟨r,hr,rfl⟩;exact valid r hr)
  have lookup : ((rs.map (encodeWeight B)).map (fun r=>(val r.1:ℚ)/val r.2))=rs.map Record.weight := by
    rw [List.map_map];apply List.map_congr_left;intro r hr
    simp only [Function.comp_apply,encodeWeight,fromNat_val _ _ (fits r hr).1,fromNat_val _ _ (fits r hr).2]
    have sign:=Int.natAbs_of_nonneg (Rat.num_pos.mpr r.positive).le
    rw [←Int.cast_natCast (R:=ℚ) (n:=r.weight.num.natAbs),sign];exact r.weight.num_div_den
  rw [lookup] at v
  exact ⟨by simpa [q,zeroRatio,Fraction.value] using v,by simpa [q,zeroRatio] using w,by simpa [q,zeroRatio] using g⟩

end MatchingPTAS.Resources.Serial
