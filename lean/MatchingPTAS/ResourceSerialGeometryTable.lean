import MatchingPTAS.ResourceSerialPower
import MatchingPTAS.ResourceSerialScoreWidth
import MatchingPTAS.ResourceSerialCeiling

namespace MatchingPTAS.Resources.Serial
open Concentration

def geometricPower {w} (base ratio : Word w) (j M : ℕ) :=
  let inner:=scalePower ratio j base 0
  let outer:=scalePower inner.result M (fromNat w 1) inner.gates
  outer

theorem geometric_power {w} (base ratio : Word w) (j M : ℕ)
    (hp:0<val base) (hr:0<val ratio) (hm:0<M)
    (fits:(val base*(val ratio)^j)^M<2^w) :
    val (geometricPower base ratio j M).result=(val base*(val ratio)^j)^M ∧
    (geometricPower base ratio j M).gates≤(j+M)*(w*(10*(w+w))) := by
  let x:=val base*(val ratio)^j
  have px:0<x:=Nat.mul_pos hp (Nat.pow_pos hr)
  have room : x<2^w:=(by simpa using Nat.pow_le_pow_right px (show 1≤M from hm) : x≤x^M).trans_lt fits
  have one:1<2^w:=lt_of_le_of_lt px room
  obtain ⟨inside,c⟩:=scale_power ratio base j 0 hr room
  let q:=scalePower ratio j base 0
  change val q.result=x at inside
  have inc:=scale_power q.result (fromNat w 1) M q.gates (by rw [inside];exact px)
    (by rw [inside,fromNat_val _ _ one,one_mul];exact fits)
  refine ⟨?_,inc.2.trans ?_⟩
  · simpa only [geometricPower,fromNat_val _ _ one,one_mul,inside] using inc.1
  · change q.gates≤_ at c;rw [Nat.add_mul];omega

def publicDegree {w} (xt xb yt yb : Word w) (j M : ℕ) :=
  let top:=geometricPower xt yt j M
  let bot:=geometricPower xb yb j M
  WithGates.mk (top.result,bot.result) (top.gates+bot.gates)

theorem public_degree (x y : PositiveRatio) (j M w : ℕ) (hm:0<M)
    (input:x.top<2^w ∧ x.bot<2^w ∧ y.top<2^w ∧ y.bot<2^w)
    (fit:(x.powProd y j M).top<2^w ∧ (x.powProd y j M).bot<2^w) :
    let degree:=publicDegree (fromNat w x.top) (fromNat w x.bot) (fromNat w y.top) (fromNat w y.bot) j M
    val degree.result.1=(x.powProd y j M).top ∧ val degree.result.2=(x.powProd y j M).bot ∧
    degree.gates≤2*((j+M)*(w*(10*(w+w)))) := by
  obtain ⟨a,b,c,d⟩:=input
  have e:=geometric_power (fromNat w x.top) (fromNat w y.top) j M
    (by simpa [fromNat_val _ _ a] using x.positiveTop) (by simpa [fromNat_val _ _ c] using y.positiveTop) hm
    (by simpa [fromNat_val _ _ a,fromNat_val _ _ c,PositiveRatio.powProd] using fit.1)
  have f:=geometric_power (fromNat w x.bot) (fromNat w y.bot) j M
    (by simpa [fromNat_val _ _ b] using x.positiveBot) (by simpa [fromNat_val _ _ d] using y.positiveBot) hm
    (by simpa [fromNat_val _ _ b,fromNat_val _ _ d,PositiveRatio.powProd] using fit.2)
  refine ⟨by simpa [publicDegree,PositiveRatio.powProd,fromNat_val _ _ a,fromNat_val _ _ c] using e.1,
    by simpa [publicDegree,PositiveRatio.powProd,fromNat_val _ _ b,fromNat_val _ _ d] using f.1,?_⟩
  exact (Nat.add_le_add e.2 f.2).trans_eq (by ring)

def publicRate {w} (xt xb yt yb : Word w) (j M : ℕ) :=
  let degree:=publicDegree xt xb yt yb j M
  let rate:=rateRegister M degree.result.1 degree.result.2
  WithGates.mk (degree.result,rate.result) (degree.gates+rate.gates)

theorem public_rate (G : Geometry) (x y : PositiveRatio) (w i : ℕ)
    (base:G.base=x.val) (ratio:G.ratio=y.val) (hm:0<G.exponent)
    (input:x.top<2^w ∧ x.bot<2^w ∧ y.top<2^w ∧ y.bot<2^w)
    (fit:(x.powProd y (G.stages-i) G.exponent).top<2^w ∧ (x.powProd y (G.stages-i) G.exponent).bot<2^w) :
    let j:=G.stages-i
    let M:=G.exponent
    let v:=x.powProd y j M
    let run:=publicRate (fromNat w x.top) (fromNat w x.bot) (fromNat w y.top) (fromNat w y.bot) j M
    val run.result.1.1=v.top ∧ val run.result.1.2=v.bot ∧ val run.result.2=G.inverseRate i ∧
    run.gates≤2*((j+M)*(w*(10*(w+w))))+(w*(6*(w+1))+6*w+9*(w+1)+(w+2)*(6*(w+2))) := by
  intro j M v run
  let deg:=publicDegree (fromNat w x.top) (fromNat w x.bot) (fromNat w y.top) (fromNat w y.bot) j M
  obtain ⟨a,b,c⟩:=public_degree x y j M w hm input fit
  change val deg.result.1=v.top at a;change val deg.result.2=v.bot at b
  obtain ⟨exact,work⟩:=rate_register M deg.result.1 deg.result.2 hm
    (by rw [a];exact v.positiveTop) (by rw [b];exact v.positiveBot)
  rw [a,b] at exact
  refine ⟨a,b,?_,Nat.add_le_add c work⟩
  apply exact.trans;congr 3
  change v.val=G.degree i
  exact (ratio_geom_value x y j M).trans (by rw [Geometry.degree,base,ratio])

end MatchingPTAS.Resources.Serial
