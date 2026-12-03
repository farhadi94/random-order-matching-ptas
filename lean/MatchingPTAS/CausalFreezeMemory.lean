import MatchingPTAS.CausalFreezeLedger

/-! Earlier/private coordinates suffice for the certificate. A successful
certificate pays for the physical round and for all later archive space. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength LocalPatterns PriceRound Acquisition Finset Sampling
open scoped Classical
variable {n k cap b m D W : ℕ}

theorem freeze_columns (c : CopyCode n k cap b) (id : Edge n↪Fin m) (t u : Fin m→EdgeTicket k D)
    (g j : Fin k) (recipe : TestRecipe k b) (w : Edge n→ℕ) (s f : Frame n k cap b)
    (before after : Finset (Record n)) (early : g.val≤j.val+1) (old : recipe.oldStart≤j.val+1)
    (causal : ∀χ,readsEarlier (c.candidate χ)) (same : ∀e l,l.val<j.val+1→t e l=u e l) :
    atFreeze c id t g j recipe w s f before after=atFreeze c id u g j recipe w s f before after := by
  have K:=fixed_only_old c D g.val s id t u before (causal s.colors) (fun e l h=>same e l (lt_of_lt_of_le h early))
  have H:=fixed_only_old c D recipe.oldStart s id t u before (causal s.colors) (fun e l h=>same e l (lt_of_lt_of_le h old))
  have gate (x) :=gate_only_prior c s D id t u j x (causal s.colors) (fun e l h=>same e l (by omega))
  have yes (x : Record n) : (promisedVotes c f D id t x)[j.val]=(promisedVotes c f D id u x)[j.val]:=
    older_tickets_preserved D (j.val+1) (c.candidate f.colors) (causal f.colors) f.policies f.policies x
      (t (id x.edge)) (u (id x.edge)) (fun _ _=>rfl) (same _) j (Nat.lt_succ_self _)
  unfold atFreeze
  simp_rw [K,H,gate,yes]

theorem freeze_rank (s : InnerSeries n k cap W) (hW : 0<W) (τ scale : ℝ) (T : ℕ→ℕ)
    (i : ℕ) (p : Test W τ) (j : Fin k) (a : SlotCertificate n) (r limit : ℕ) (γ : ℚ)
    (good : a.passes r limit γ)
    (edge : a.candidates=(s.J i).filter (fun e=>publicTest (s.data hW i) τ p e))
    (mask : a.eligible=boolSet (vertexTest (s.data hW i) τ p (testPrices s hW τ T i)))
    (kept : a.selected⊆edgeSet (s.eligibleSlot hW τ i p j))
    (charge : (((3*γ*r:ℚ):ℝ))≤(1/33:ℝ)*(s.data hW i).mu τ/4*scale) :
    slotRank s hW τ (1/33) scale T i p j :=
  routed_rank s hW τ scale T i p j a.candidates a.selected a.eligible _ edge mask kept charge good.2

theorem snapshot_clean (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m) (z : Master n k cap b m D)
    (g j : Fin k) (N r limit : ℕ) (recipe : TestRecipe k b) (w : Edge n→ℕ) (γ : ℚ)
    (a : SlotCertificate n) (recorded : recordedCertificate G c id g j N recipe w z=some a) :
    z∉freezeFault G c id g j N recipe w r limit γ ↔ a.passes r limit γ := by
  change (¬∃cert,recordedCertificate G c id g j N recipe w z=some cert ∧ ¬cert.passes r limit γ) ↔ _
  simp [recorded]

end MatchingPTAS.CausalCall
