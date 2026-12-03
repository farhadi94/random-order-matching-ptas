import MatchingPTAS.CausalMasterRisk
import MatchingPTAS.CausalProgramExecution

/-! The two fixed original-label populations at a price test are disjoint,
and the available comparison graph uses exactly the unconsumed original
records outside the earlier frozen matching subgraph. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

def atGroup (c : CopyCode n k cap b) (j : Fin k) (f : Frame n k cap b) (vote : Record n→Vector Bool k)
    (U : Finset (Record n)) := U.filter (fun x=>c.candidate f.colors j (vote x) x)

theorem origin_sets (G : GraphInput n) (c : CopyCode n k cap b) (s : Position n k cap b) (ready : consumed G s)
    (f : Frame n k cap b) (on : s.1.current=some f) (j : Fin k) (vote : Record n→Vector Bool k)
    (guarded : ∀x,c.candidate f.colors j (vote x) x=true→beforeHit (c.group j).val (vote x)=false) :
    let K:=tagged f.boxes vote (c.group j).val s.2
    let J:=atGroup c j f vote s.2
    K⊆G.records ∧ J⊆G.records ∧ Disjoint (edgeSet K) (edgeSet J) ∧
      edgeSet (s.2 \ K)=(G.edges \ edgeSet K) \ edgeSet (G.records \ s.2) := by
  intro K J
  have spent (x) (hx : x∈sourceRows f.boxes) : x∈G.records \ s.2:=by
    obtain ⟨a,ha⟩:=(sourceRows_iff _ _).mp hx
    exact ((ready.2 f on) a).1 x ha
  have entries (x) (hx : x∈K) : x∈G.records:=by
    rcases mem_union.mp hx with seen|offer
    · exact (mem_sdiff.mp (spent x (List.mem_filter.mp (List.mem_toFinset.mp seen)).1)).1
    · exact ready.1 (mem_filter.mp offer).1
  have incoming : J⊆G.records:=(filter_subset _ _).trans ready.1
  have apart (x) (inK : x∈K) (inJ : x∈J) : False:=by
    obtain ⟨unread,passed⟩:=mem_filter.mp inJ
    rcases mem_union.mp inK with seen|old
    · exact (mem_sdiff.mp (spent x (List.mem_filter.mp (List.mem_toFinset.mp seen)).1)).2 unread
    · have hi:=guarded x passed
      have hj : beforeHit (c.group j).val (vote x)=true:=(mem_filter.mp old).2
      rw [hi] at hj;contradiction
  refine ⟨entries,incoming,disjoint_left.mpr ?_,?_⟩
  · rintro e hK hJ
    obtain ⟨x,hx,ex⟩:=mem_image.mp hK
    obtain ⟨y,hy,ey⟩:=mem_image.mp hJ
    exact apart x hx (record_injective G (incoming hy) (entries x hx) (ey.trans ex.symm) ▸ hy)
  · have data : edgeSet G.records=G.edges:=edgeSet_records G
    rw [←data]
    ext e
    constructor
    · intro he;obtain ⟨x,hx,rfl⟩:=mem_image.mp he
      obtain ⟨yes,notOld⟩:=mem_sdiff.mp hx
      have orig:=ready.1 yes
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem Record.edge orig,?_⟩,?_⟩
      · rintro bad;obtain ⟨y,hy,eq⟩:=mem_image.mp bad
        exact notOld (record_injective G (entries y hy) orig eq ▸ hy)
      · rintro bad;obtain ⟨y,hy,eq⟩:=mem_image.mp bad
        have pair:=mem_sdiff.mp hy
        exact pair.2 (record_injective G orig pair.1 eq.symm ▸ yes)
    · intro hp;obtain ⟨inner,unseen⟩:=mem_sdiff.mp hp
      obtain ⟨orig,notOld⟩:=mem_sdiff.mp inner
      obtain ⟨x,hx,rfl⟩:=mem_image.mp orig
      apply mem_image.mpr;refine ⟨x,mem_sdiff.mpr ⟨?_,?_⟩,rfl⟩
      · by_contra non;exact unseen (mem_image_of_mem Record.edge (mem_sdiff.mpr ⟨hx,non⟩))
      · exact fun saved=>notOld (mem_image_of_mem Record.edge saved)

theorem ProgramRecipe.price_sources {W O I : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ)
    (G : GraphInput n) (unit : Record n→ℕ) (s : Position n a.K cap a.B) (ready : consumed G s)
    (f : Frame n a.K cap a.B) (on : s.1.current=some f) (o : Fin O) (i : Fin I) (p : PriceRound.Test W (τ:ℝ))
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket a.K D) :
    let c:=a.code (cap:=cap) unit
    let j:=assigned o i.val I (priceID p)
    let vote:=promisedVotes c f D id tab
    let K:=tagged f.boxes vote (c.group j).val s.2
    let J:=atGroup c j f vote s.2
    K⊆G.records ∧ J⊆G.records ∧ Disjoint (edgeSet K) (edgeSet J) ∧
      edgeSet (s.2 \ K)=(G.edges \ edgeSet K) \ edgeSet (G.records \ s.2) := by
  intro c j vote K J
  apply origin_sets G c s ready f on j vote
  intro x ok
  have route:=a.routing (cap:=cap) unit o i p f.colors (vote x) x
  rw [route.1]
  rw [route.2.2,Bool.and_eq_true] at ok
  simpa using ok.1

end MatchingPTAS.CausalCall
