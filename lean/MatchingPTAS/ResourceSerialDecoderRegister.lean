import MatchingPTAS.ResourceSerialRun
import MatchingPTAS.ResourceSerialRegions

namespace MatchingPTAS.Resources.Serial
open Improvement

/-- The physical EOF pass can stop or suspend between local searches with
only a row mask for its incumbent. Its control counter is an external bounded
cursor; no history of earlier matchings is kept. -/
def decoderStep {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u L W : ℕ) (B : Finset (Edge n)) (weights : ∀e,retainedWeight bank unit e≤W)
    (fit : L^2*W<2^u) (M : {F : Finset (Edge n)//F⊆B}) : WithGates (Option {F : Finset (Edge n)//F⊆B}) :=
  let search:=seek ids bank unit u L B M.1
  match hit:search.result with
  | none=>⟨none,search.gates⟩
  | some s=>
    let y:=gainRows ids bank unit u B M.1 s
    have src:y.result⊆B:=by
      have eq:=(seek_spec ids bank unit u W L B.card B M.1 le_rfl (Finset.card_le_card M.2) weights fit).1
      have found : findRegion B M.1 (retainedWeight bank unit) L=some s:=by rw [←fastFind_eq,←eq];exact hit
      have size:=(findRegion_spec B M.1 (retainedWeight bank unit) L).1 s found
      rw [show y.result=_ from (gain_rows ids bank unit u W L B.card B M.1 s size.2 le_rfl weights fit).1]
      apply Finset.union_subset
      · exact (Finset.filter_subset ..).trans M.2
      · rw [fastOpt_eq];exact (localOpt_spec _ _).1.1.trans (Finset.filter_subset ..)
    ⟨some ⟨y.result,src⟩,search.gates+y.gates⟩

def decoderLoop {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u L W : ℕ) (B : Finset (Edge n)) (weights : ∀e,retainedWeight bank unit e≤W) (fit : L^2*W<2^u) :
    ℕ→{F : Finset (Edge n)//F⊆B}→ℕ→WithGates {F : Finset (Edge n)//F⊆B}
  | 0,M,paid=>⟨M,paid⟩
  | i+1,M,paid=>let s:=decoderStep ids bank unit u L W B weights fit M
                 match s.result with
                 | none=>⟨M,paid+s.gates⟩
                 | some m=>decoderLoop ids bank unit u L W B weights fit i m (paid+s.gates)

theorem decoder_loop {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u L W : ℕ) (B : Finset (Edge n)) (weights : ∀e,retainedWeight bank unit e≤W) (fit : L^2*W<2^u)
    (fuel : ℕ) (M : {F : Finset (Edge n)//F⊆B}) (paid : ℕ) :
    let real:=decoderLoop ids bank unit u L W B weights fit fuel M paid
    let spec:=solveArchive ids bank unit u L B fuel M.1 paid
    real.result.1=spec.result ∧ real.gates=spec.gates:=by
  induction fuel generalizing M paid with
  | zero=>exact ⟨rfl,rfl⟩
  | succ f ih=>
    cases e:(seek ids bank unit u L B M.1).result with
    | none=>
      have de : decoderStep ids bank unit u L W B weights fit M=⟨none,(seek ids bank unit u L B M.1).gates⟩:=by
        unfold decoderStep;dsimp only;split
        · rfl
        · rename_i eq;rw [e] at eq;contradiction
      simp [solveArchive,decoderLoop,de,e]
    | some s=>
      let g:=gainRows ids bank unit u B M.1 s
      have inside:g.result⊆B:=by
        have eq:=(seek_spec ids bank unit u W L B.card B M.1 le_rfl (Finset.card_le_card M.2) weights fit).1
        have found : findRegion B M.1 (retainedWeight bank unit) L=some s:=by rw [←fastFind_eq,←eq];exact e
        have size:=(findRegion_spec B M.1 (retainedWeight bank unit) L).1 s found
        rw [show g.result=_ from (gain_rows ids bank unit u W L B.card B M.1 s size.2 le_rfl weights fit).1]
        apply Finset.union_subset
        · exact (Finset.filter_subset ..).trans M.2
        · rw [fastOpt_eq];exact (localOpt_spec _ _).1.1.trans (Finset.filter_subset ..)
      have de : ∃src : g.result⊆B,decoderStep ids bank unit u L W B weights fit M=
          ⟨some ⟨g.result,src⟩,(seek ids bank unit u L B M.1).gates+g.gates⟩:=by
        unfold decoderStep
        dsimp only
        split
        · rename_i eq;rw [e] at eq;contradiction
        · rename_i s' eq
          have same:s'=s:=Option.some.inj (eq.symm.trans e)
          subst s'
          exact ⟨inside,rfl⟩
      obtain ⟨src,de⟩:=de
      simp only [solveArchive,decoderLoop,de,e]
      rw [Nat.add_assoc]
      exact ih _ _

def decoderMask {n k cap b} (s : Frame n k cap b) :
    Codec {F : Finset (Edge n)//F⊆retainedGraph (fun j : Fin k=>s.boxes[j.val])} (pool s).length where
  put M := (poolCodec (pool s)).put ⟨M.val,M.property.trans (permanent_pool s)⟩
  inj:=by
    intro x y h
    have p:=(poolCodec (pool s)).inj h
    exact Subtype.ext (congrArg (fun x : PoolSet (pool s)=>x.val) p)

theorem eof_registers {n k cap b} (s : Frame n k cap b) (L v : ℕ) (hn:n≤2^v) :
    (pool s).length≤2*k*cap ∧ (n+1)^L≤2^((v+1)*L) ∧ 2^(L^2)<2^(L^2+1) := by
  refine ⟨pool_length s,?_,by apply Nat.pow_lt_pow_right (by decide);omega⟩
  rw [pow_mul]
  have p:=Nat.two_pow_pos v
  exact Nat.pow_le_pow_left (by rw [pow_succ];omega) _

end MatchingPTAS.Resources.Serial
