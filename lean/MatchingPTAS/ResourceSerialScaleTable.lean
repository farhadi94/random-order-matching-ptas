import MatchingPTAS.ResourceSerialPower
import MatchingPTAS.ResourceSerialStageRatio

namespace MatchingPTAS.Resources.Serial

/-- Form both scale fields in one width, using the unreduced physical
degree numerator and denominator. -/
def scaleFields {w} (amountN amountD degreeN degreeD rate C : Word w) :=
  let nt:=shortProduct amountN degreeD
  let dt:=shortProduct amountD degreeN
  let numerator:=shortProduct nt.result rate
  let denominator:=shortProduct dt.result C
  WithGates.mk (numerator.result,denominator.result) (nt.gates+dt.gates+numerator.gates+denominator.gates)

theorem scale_fields {w} (a b c d rate C : Word w) (rpos:0<val rate) (cpos:0<val C)
    (top:val a*val d*val rate<2^w) (bot:val b*val c*val C<2^w) :
    let valFields:=scaleFields a b c d rate C
    val valFields.result.1=val a*val d*val rate ∧ val valFields.result.2=val b*val c*val C ∧
    valFields.gates≤4*(w*(10*(w+w))) := by
  obtain ⟨n,hn⟩:=short_product a d ((Nat.le_mul_of_pos_right _ rpos).trans_lt top)
  obtain ⟨z,hz⟩:=short_product b c ((Nat.le_mul_of_pos_right _ cpos).trans_lt bot)
  obtain ⟨x,hx⟩:=short_product (shortProduct a d).result rate (by rw [n];exact top)
  obtain ⟨y,hy⟩:=short_product (shortProduct b c).result C (by rw [z];exact bot)
  exact ⟨x.trans (by rw[n]),y.trans (by rw[z]),(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn hz) hx) hy).trans_eq (by ring)⟩

end MatchingPTAS.Resources.Serial
