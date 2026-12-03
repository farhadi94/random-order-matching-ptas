import MatchingPTAS.SamplingTunedReference
import MatchingPTAS.CausalProspectiveRows

/-! The public candidate gate of a numbered test uses only ticket columns
strictly before its entire simultaneous freeze group. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources
variable {O I W n cap D m : ℕ} {τ : ℚ}

theorem frozen_gate (a : ProgramRecipe O I W τ) (units : Record n→ℕ)
    (j : Fin a.K) (base term : Frame n a.K cap a.B) (id : Edge n↪Fin m)
    (t u : Fin m→EdgeTicket a.K D) :
    let c:=a.code (cap:=cap) units
    let cut:=(c.group j).val
    term.colors=base.colors → (∀h : Fin a.K,h.val<cut→term.policies[h.val]=base.policies[h.val]) →
    (∀e h,h.val<cut→t e h=u e h) →
    ∀x,c.candidate term.colors j (promisedVotes c term D id t x) x=
      c.candidate base.colors j (promisedVotes c base D id u x) x := by
  intro c cut colors pol table x
  let v:=promisedVotes c term D id t x
  let v':=promisedVotes c base D id u x
  have cause : readsEarlier (c.candidate base.colors):=configured_earlier (priceSlots W τ) (a.baseCode (cap:=cap) units) a.edgeTest base.colors
  have same:=older_tickets_preserved D cut (c.candidate base.colors) cause term.policies base.policies x
    (t (id x.edge)) (u (id x.edge)) pol (table (id x.edge))
  have agree : bitAgree cut v v':=by unfold v v' promisedVotes;rw [colors];exact same
  change ((!beforeHit cut v) && a.edgeTest term.colors j x)=((!beforeHit cut v') && a.edgeTest base.colors j x)
  rw [before_agrees cut v v' agree,colors]

end MatchingPTAS.CausalCall
