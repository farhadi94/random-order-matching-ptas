import MatchingPTAS.ResourceSerialControllerPanels
import MatchingPTAS.ResourceSerialOperation
import MatchingPTAS.ResourceClockSpace

/-! Bit capacity of the registers retained between two original records,
including their chronological window counter. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

def RegisterMachine.reachedOption (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A U H : ℕ)
    (model : m.Model P A H) (s : {z // m.valid P A U z}) :
    Option (ReachedFrame n a.K cap a.B w m.B (val m.one) A U m.S) :=
  match s with
  | ⟨none,_⟩=>none
  | ⟨some f,h⟩=>
    some ⟨f,fun j=>⟨fun x hx=>model.link x ((h.1.2 j).1 _ hx),fun x hx=>model.link x ((h.1.2 j).2 _ hx)⟩,h.2⟩

theorem RegisterMachine.reachedOption_value (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A U H : ℕ)
    (model : m.Model P A H) (s : {z // m.valid P A U z}) :
    (m.reachedOption P A U H model s).map Subtype.val=s.val:=by
  rcases s with ⟨_|f,h⟩ <;> rfl

def RegisterMachine.heldField (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A U H q : ℕ)
    (model : m.Model P A H) (cmds : List (Window a.K)) (room : cmds.length≤2^q) :
    FieldCode (CompactPC cmds cmds.length q × {s // m.valid P A U s})
      (((q+q+1)+(q+q+1)*cmds.length)+(1+frameShape n a.K cap a.B m.B v w m.clockWidth)) :=
  let clock:=pcCodec cmds room cmds.length
  let reg:=(reachedField (n:=n) (k:=a.K) (cap:=cap) (b:=a.B) (w:=w) (B:=m.B) (D:=val m.one)
    (A:=A) (U:=U) m.ids model.stamp).opt
  let holder:=reg.pull (m.reachedOption P A U H model) (by
    intro x y eq;apply Subtype.ext;rw [←m.reachedOption_value P A U H model x,←m.reachedOption_value P A U H model y,eq])
  (⟨clock.put,clock.inj⟩ : FieldCode _ _).pair holder

end MatchingPTAS.Resources.Serial
