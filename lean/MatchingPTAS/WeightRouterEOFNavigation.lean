import MatchingPTAS.WeightRouterEOFProbeCircuit
import MatchingPTAS.ResourceSerialDecoderRegister

/-! Physical region addresses and ambient mask writes for the last independent-set
search. The descending cursors retain their output between iterations. -/
namespace MatchingPTAS.Resources.Serial
open Improvement ProbeWires Finset
variable {n v:ℕ}

def navigationWidth (v L:ℕ) := (v+1)*(L+1)+2

private theorem address_fit (ids:n≤2^v) (L:ℕ) :
    n+1<2^navigationWidth v L ∧ (n+1)^L≤2^navigationWidth v L := by
  have base:n+1≤2^(v+1):=by have:=Nat.two_pow_pos v;rw [pow_succ];omega
  have pow:(n+1)^L≤2^((v+1)*L):=by rw [pow_mul];exact Nat.pow_le_pow_left base _
  have lt:v+1<navigationWidth v L:=by dsimp [navigationWidth];rw [Nat.mul_succ];omega
  have le:(v+1)*L≤navigationWidth v L:=by dsimp [navigationWidth];rw [Nat.mul_succ];omega
  exact ⟨base.trans_lt (Nat.pow_lt_pow_right (by decide) lt),pow.trans (Nat.pow_le_pow_right (by decide) le)⟩

def navigate (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) : WithGates (Finset (Fin n)) :=
  let t:=regionBits (address_fit ids L).1 z
  ⟨t.1,t.2⟩

def addressWork (v L:ℕ) :=
  let w:=navigationWidth v L
  L*(w*(6*(w+1)))+L*(6*w+1)

theorem navigate_spec (ids:n≤2^v) (L:ℕ) (z:Fin ((n+1)^L)) :
    (navigate ids L z).result=region n L z ∧ (navigate ids L z).gates=addressWork v L :=
  region_bits (address_fit ids L).1 z (z.isLt.trans_le (address_fit ids L).2)

def finishVisit (ids:n≤2^v) (L:ℕ) (x:Option (Fin ((n+1)^L))) (g:ℕ) : WithGates (Option (Finset (Fin n))) :=
  match x with
  |none=>⟨none,g⟩
  |some z=>⟨some (navigate ids L z).result,g+(navigate ids L z).gates⟩

def enumeratedSeek {k m} (ids:n≤2^v) (bank:Bank n k m) (unit:Record n→ℕ)
    (u L:ℕ) (E M:Finset (Edge n)) :=
  let test:=fun z:Fin ((n+1)^L)=>
    let s:=navigate ids L z
    let c:=regionCheck ids bank unit u E M s.result
    (⟨c.result,s.gates+c.gates⟩:WithGates Bool)
  let h:=firstHit test ((n+1)^L) le_rfl 0
  finishVisit ids L h.result h.gates

theorem enumerated_seek {m} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ)
    (u W L:ℕ) (E M:Finset (Edge n)) (cap:E.card≤m) (old:M⊆E)
    (weights:∀e,retainedWeight bank unit e≤W) (fit:L^2*W<2^u) :
    let h:=enumeratedSeek ids bank unit u L E M
    h.result=(seek ids bank unit u L E M).result ∧
    h.gates≤(n+1)^L*(addressWork v L+tapeMemory L m v u)+addressWork v L := by
  intro h
  let N:=(n+1)^L
  let test:=fun z:Fin N=>
    let s:=navigate ids L z
    let c:=regionCheck ids bank unit u E M s.result
    (⟨c.result,s.gates+c.gates⟩:WithGates Bool)
  let plain:=fun z:Fin N=>regionCheck ids bank unit u E M (region n L z)
  have same (z:Fin N):(test z).result=(plain z).result:=by dsimp [test,plain];rw [(navigate_spec ids L z).1]
  let limit:=addressWork v L+tapeMemory L m v u
  have per (z:Fin N):(test z).gates≤limit:=by
    change (navigate ids L z).gates+(regionCheck ids bank unit u E M (navigate ids L z).result).gates≤_
    rw [(navigate_spec ids L z).1,(navigate_spec ids L z).2]
    have t:=(flat_tapes ids bank unit u W L E M (region n L z) (region_le ..) cap ((card_le_card old).trans cap) weights fit).1
    rw [probe_len] at t
    exact Nat.add_le_add_left t _
  have left:=first_hit test limit per N le_rfl 0
  have right:=first_hit plain (probeGates n 1 m v u L m) (fun z=>(region_check ids bank unit u W L m E M
    (region n L z) (region_le ..) cap ((card_le_card old).trans cap) weights fit).2) N le_rfl 0
  have eq:(firstHit test N le_rfl 0).result=(firstHit plain N le_rfl 0).result:=by
    rw [left.1,right.1];exact congrArg (fun f=>firstPassing f N le_rfl) (funext same)
  have bound : (firstHit test N le_rfl 0).gates≤N*limit:=by simpa only [Nat.zero_add] using left.2
  let visit:=firstHit test N le_rfl 0
  let spec:=firstHit plain N le_rfl 0
  change (finishVisit ids L visit.result visit.gates).result=spec.result.map (region n L) ∧
    (finishVisit ids L visit.result visit.gates).gates≤N*limit+addressWork v L
  change visit.result=spec.result at eq
  rw [←eq]
  cases got:visit.result with
  |none=>exact ⟨rfl,bound.trans (Nat.le_add_right ..)⟩
  |some z=>exact ⟨congrArg some (navigate_spec ids L z).1,by
                  change visit.gates+(navigate ids L z).gates≤_
                  rw [(navigate_spec ids L z).2];exact Nat.add_le_add_right bound _⟩

end MatchingPTAS.Resources.Serial
