import MatchingPTAS.CausalCurrentSources
import MatchingPTAS.CausalFreezeMemory
import MatchingPTAS.SamplingFrozenGate

/-! The candidate graph used by the frozen certificate is exactly the
public threshold subgraph of the unread comparison, including the
removal of earlier archives. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset PriceRound UnknownLength
open scoped Classical
variable {O I W n cap m D : ℕ} {τ : ℚ}

theorem freeze_candidate_graph (a : ProgramRecipe O I W τ) (unit : Record n→ℕ)
    (o : Fin O) (i : Fin I) (p : Test W (τ:ℝ)) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket a.K D)
    (G : GraphInput n) (st : Position n a.K cap a.B) (entry exit : Frame n a.K cap a.B) (after : Finset (Record n))
    (s : InnerSeries n a.K cap W) (hW : 0<W) :
    let c:=a.code (cap:=cap) unit
    let j:=assigned o i.val I (priceID p)
    let g:=c.group j
    let data:=s.data hW i.val
    let cert:=atFreeze c id tab g j (a.recipes j) s.w entry exit st.2 after
    consumed G st → st.1.current=some entry → G.edges=s.G →
    fixedReference c D g.val entry id tab st.2=s.K i.val → edgeSet (G.records \ st.2)=s.early i.val →
    data.side=cutBit entry.colors (a.cut o) → (∀x∈G.records,(x.weight:ℝ)=data.wr x.edge) →
    cert.candidates=(s.J i.val).filter (fun e=>publicTest data (τ:ℝ) p e) := by
  intro c j g data cert valid on orig saved elapsed side weights
  let vote:=promisedVotes c entry D id tab
  let T:=tagged entry.boxes vote g.val st.2
  let U:=st.2 \ T
  have src:=a.price_sources G unit st valid entry on o i p id tab
  have unread : edgeSet U=s.J i.val:=by
    change edgeSet (st.2 \ T)=_
    rw [src.2.2.2,show edgeSet T=s.K i.val from saved,elapsed,orig];rfl
  have clean (x : Record n) (hx : x∈st.2) : x∈U ↔ beforeHit g.val (vote x)=false:=by
    have missed : x∉sourceRows entry.boxes:=by
      intro yes;obtain ⟨q,hq⟩:=(sourceRows_iff _ _).mp yes
      exact (mem_sdiff.mp (((valid.2 entry on) q).1 x hq)).2 hx
    have no : x∉(maskRows entry.boxes (fun mask _=>beforeHit g.val mask)).toFinset:=
      fun bad=>missed (List.mem_filter.mp (List.mem_toFinset.mp bad)).1
    simp [U,T,tagged,hx,no]
  have coordsAt : coords j=(o,i.succ,p):=by change coords (assigned ..)=_;rw [ProgramRecipe.assigned_eq,coords_slot]
  have route (x : Record n) (hx : x∈st.2) :
      c.candidate entry.colors j (vote x) x=(!beforeHit g.val (vote x) && publicTest data (τ:ℝ) p x.edge):=by
    change (!beforeHit g.val (vote x) && a.edgeTest entry.colors j x)=_
    congr 1
    apply route_price_check data (τ:ℝ) p (fun l=>a.cut (coords l).1) a.toll entry.colors j x
    · simpa [coordsAt] using side
    · exact a.grid_toll o i p
    · exact weights x (valid.1 hx)
  rw [←unread]
  change edgeSet (st.2.filter (fun x=>c.candidate entry.colors j (vote x) x))=_
  ext e
  constructor
  · intro mem
    obtain ⟨x,hx,rfl⟩:=mem_image.mp mem
    obtain ⟨un,bit⟩:=mem_filter.mp hx
    rw [route x un,Bool.and_eq_true,Bool.not_eq_true'] at bit
    exact mem_filter.mpr ⟨mem_image_of_mem Record.edge ((clean x un).mpr bit.1),bit.2⟩
  · intro mem
    obtain ⟨h,yes⟩:=mem_filter.mp mem
    obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    have un:= (mem_sdiff.mp hx).1
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨un,by rw [route x un, (clean x un).mp hx,yes];rfl⟩,rfl⟩

theorem raw_within_source (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (g j : Fin k) (recipe : TestRecipe k b) (w : Edge n→ℕ) (f term : Frame n k cap b)
    (before after : Finset (Record n)) (left : after⊆before)
    (causal : readsEarlier (c.candidate term.colors))
    (gate : ∀x,frozenGate c term D id tab j x=frozenGate c f D id tab j x) :
    let cert:=atFreeze c id tab g j recipe w f term before after
    cert.selected⊆cert.candidates := by
  intro cert e he
  obtain ⟨x,hx,rfl⟩:=mem_image.mp he
  obtain ⟨present,bit⟩:=mem_filter.mp hx
  rw [show (promisedVotes c term D id tab x)[j.val]=_ from vote_coordinate (c.candidate term.colors) causal term.policies x _ j] at bit
  simp only [Bool.and_eq_true] at bit
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨left present,(gate x) ▸ bit.1.2⟩,rfl⟩

end MatchingPTAS.CausalCall
