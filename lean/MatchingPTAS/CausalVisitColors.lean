import MatchingPTAS.CausalVisitFields
import MatchingPTAS.CausalTerminalFields

/-! Frame colors used in the price callback are the same bits recovered
from the terminal history. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset
open scoped Classical
variable {n k cap b m D : ℕ}

theorem GroupVisit.colors_at_entry (G : GraphInput n) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m) (pre late : List (Window k×Request))
    (g : Fin k) (q : ℚ) (den : ℕ→ℕ) (N : ℕ) (z : Master n k cap b m D)
    (v : GroupVisit G c colors guard id pre late g q den N z) (f : Frame n k cap b)
    (live : v.start.1.current=some f) (causal : ∀χ,readsEarlier (c.candidate χ)) : f.colors=z.2.colors := by
  obtain ⟨u,_,_,begin⟩:=calendar_prefix_witness c guard id z.1 pre (v.initial,G.records) v.start v.previous
  have tail:=(v.following G c colors guard id pre late g q den N z).2
  obtain ⟨p,_,xs,_,endPath⟩:=calendar_tail_witness c guard id z.1 _ v.start z tail
  have finish:=journal_color_kept c guard id z.1 _ _ _ endPath
  have entry:=journal_color_kept c guard id z.1 u.1 _ _ begin
  have hit:=v.init
  obtain ⟨χ,_,h⟩:=(PMF.mem_support_map_iff _ _ _).mp hit
  have fields : v.initial.colors=χ:=by rw [←h]
  let initialFrame : Frame n k cap b:=emptyFrame χ
  have first : v.initial.current=some initialFrame:=by
    by_cases ok : guard initialFrame
    · rw [←h];simpa [initialFrame] using (show (if guard initialFrame then some initialFrame else none)=some initialFrame from by simp [ok])
    · have dead : v.initial.current=none:=by rw [←h];change (if guard initialFrame then some initialFrame else none)=none;simp [ok]
      have clash := (stopped_persists c guard D id z.1 u.1 _ _ dead begin).symm.trans live
      contradiction
  have zero : ∀op∈u.1,preservesPrefix c 0 op:=by intro op _;cases op with | boundary w=>exact fun j hj=>(Nat.not_lt_zero _ hj).elim | arrival _ _=>trivial
  have clean : samePrefix 0 initialFrame initialFrame.boxes (v.initial):=by
    intro x eq;rw [first] at eq;cases eq;exact ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
  have eq:=(unchanged_prefix_slots c guard D 0 id z.1 initialFrame (causal _) u.1 zero _ _ _ clean begin f live).1
  calc
    f.colors=χ:=eq
    _=z.2.colors:=(finish.trans (entry.trans fields)).symm

end MatchingPTAS.CausalCall
