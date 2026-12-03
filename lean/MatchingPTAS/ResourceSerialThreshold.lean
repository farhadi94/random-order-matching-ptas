import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourcePriceCallback

namespace MatchingPTAS.Resources.Serial

def firstWire : Word 1→Bool | .bit b _=>b

def pricePass {k b} (r : TestRecipe k b) (side : Bool) (amount : ℕ) : Bool :=
  decide ((amount:ℚ)/((r.common:ℚ)^2)^r.iterations ≤
    min (r.priceLimit:ℚ) (((if side then r.left else r.right:ℕ):ℚ)*r.tau))

def priceLimitROM {k b} (r : TestRecipe k b) (side : Bool) (u : ℕ) :=
  makeROM u (fun x=>Word.bit (pricePass r side (val x)) .nil)

def priceCompare {k b u} (r : TestRecipe k b) (side : Bool) (x : Word u) : WithGates Bool :=
  let l:=readROM (priceLimitROM r true u) x
  let h:=readROM (priceLimitROM r false u) x
  let out:=muxBit side (firstWire l.result) (firstWire h.result)
  ⟨out.result,l.gates+h.gates+out.gates⟩

theorem price_compare {k b u} (r : TestRecipe k b) (side : Bool) (x : Word u) :
    (priceCompare r side x).result=pricePass r side (val x) ∧ (priceCompare r side x).gates≤2*(2^u*4)+4 := by
  have each (s : Bool) : firstWire (readROM (priceLimitROM r s u) x).result=pricePass r s (val x) ∧
      (readROM (priceLimitROM r s u) x).gates≤2^u*4:=by
    obtain ⟨eq,c⟩:=rom_exact (fun y=>Word.bit (pricePass r s (val y)) .nil) x
    exact ⟨congrArg firstWire eq,(Nat.le_add_right ..).trans c.le⟩
  obtain ⟨l,lc⟩:=each true;obtain ⟨h,hc⟩:=each false
  constructor
  · cases side <;> simp [priceCompare,muxBit,gNot,gAnd,gOr,l,h]
  · change (readROM (priceLimitROM r true u) x).gates+(readROM (priceLimitROM r false u) x).gates+4≤_;omega

end MatchingPTAS.Resources.Serial
