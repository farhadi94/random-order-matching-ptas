import MatchingPTAS.ResourceSerialStartupCost
import MatchingPTAS.ResourceSerialTableMemory

namespace MatchingPTAS.Resources.Serial

abbrev PublicImage (k S u r o q d z:ℕ) :=
  Vector (ROM r ((u+u)+u)) (2*k) × Word o × Vector (Word z) k ×
  Vector ((Word o×(Word q×Word q))×(Word d×Word d)) (k*(S+1))

def publicImageBits (k S u r o q d z:ℕ) :=
  (r*2^((u+u)+u))*(2*k)+(o+(z*k+((o+(q+q))+(d+d))*(k*(S+1))))

/-- A literal bit layout for all per-slot output tables. The last pair
of words stores the raw degree increment while the rate ROM is filled.
Its slot may be reused after initialization. -/
def publicImageCodec (k S u r o q d z:ℕ) :
    Codec (PublicImage k S u r o q d z) (publicImageBits k S u r o q d z):=
  ((romCodec r ((u+u)+u)).vec (2*k)).pair ((stackWord o).pair (((stackWord z).vec k).pair
    ((((stackWord o).pair ((stackWord q).pair (stackWord q))).pair ((stackWord d).pair (stackWord d))).vec (k*(S+1)))))

/-- The whole completed bit image, together with **every gate output**
in the compiled initialization ledger, has a polynomial-size encoding
in the confidence and vertex logarithm alone. -/
theorem setup_image_bound (k s M T H c Q L R C : ℕ) :
    ∃P:Polynomial ℕ,∀v,
    let S:=max T H*v;let u:=wordBits (T*v+1)
    let r:=R*v^2+1;let o:=Q*v^2+2+L*v;let q:=(2*(s+s*(H+1)*M+1)+c+1)*v
    let d:=(2*(s+s*(T+1)*M+1)+1)*v;let z:=C*v+1
    publicImageBits k S u r o q d z+publicWork k s M T H c Q L v≤P.eval v:=by
  let m:=max T H;let b:=2*(s+s*(H+1)*M+1)+c+1;let a:=2*(s+s*(T+1)*M+1)+1
  let f:=fun v=>(R*v^2+1)*(8*(T*v+1)^3)*(2*k)+
    ((Q*v^2+2+L*v)+((C*v+1)*k+(((Q*v^2+2+L*v)+(b*v+b*v))+(a*v+a*v))*(k*(m*v+1))))+
    publicWork k s M T H c Q L v
  have poly:PolyCost f:=by
    have work:=public_work_poly k s M T H c Q L
    dsimp only [f];polycost
  obtain ⟨P,pay⟩:=poly;refine ⟨P,?_⟩
  intro v S u r o q d z
  have nodes:=rate_table_size (T*v)
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right (2*k) (Nat.mul_le_mul_left r nodes)) _) _).trans (pay v)

end MatchingPTAS.Resources.Serial
