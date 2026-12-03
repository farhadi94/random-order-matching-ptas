import MatchingPTAS.WeightReachedDirectory

/-! A directory carries its key order between arrivals. Its shape and
uniqueness invariants are preserved by construction, so a transition needs
only the current directory and arriving record. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open WeightSparseBank Resources UnknownLength

structure OrderedDirectory (b : ℕ) (σ : Type) where
  maximum : ℚ
  positive : 0≤maximum
  keys : List (Key b)
  once : keys.Nodup
  states : keys.toFinset → σ

def OrderedDirectory.erase (s : OrderedDirectory b σ) : State (Key b) σ :=
  ⟨⟨s.maximum,s.keys.toFinset⟩,s.states⟩

def emptyDirectory (b : ℕ) (σ : Type) : OrderedDirectory b σ :=
  ⟨0,le_rfl,[],List.nodup_nil,fun k=>False.elim (by simpa using k.property)⟩

def childImage (f : α → β) (z : MeteredChild α) : MeteredChild β := ⟨f z.value,z.stored,z.work,z.peak⟩

def OrderedDirectory.rows (s : OrderedDirectory b σ) := materialize s.erase s.keys (fun _ h=>List.mem_toFinset.mpr h)

def orderedDispatch {n b : ℕ} (hb : 1<b) (A : Labeled n) (s : OrderedDirectory b A.core.State)
    (x : Record n) (resident : A.core.State → ℕ) (initial : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State)) :=
  let d:=(serialUpdate b s.keys s.maximum x).result
  let spec:=update_spec hb s.keys s.once s.maximum s.positive x
  let positive : 0≤d.maximum:=spec.1 ▸ s.positive.trans (le_max_left s.maximum x.weight)
  let p:=meteredOn d.keys spec.2.2.1 (fun k=>meteredKey A x s.rows d k.val resident initial advance)
  p.map (childImage (fun z=>(⟨d.maximum,positive,d.keys,spec.2.2.1,z⟩ : OrderedDirectory b A.core.State)))

theorem ordered_dispatch_project {n b : ℕ} (hb : 1<b) (A : Labeled n) (s : OrderedDirectory b A.core.State)
    (x : Record n) (resident : A.core.State → ℕ) (initial : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State)) :
    let d:=(serialUpdate b s.keys s.maximum x).result
    let once:=(update_spec hb s.keys s.once s.maximum s.positive x).2.2.1
    (orderedDispatch hb A s x resident initial advance).map (childImage OrderedDirectory.erase)=
      chargeDirectory A x s.rows d once resident initial advance := by
  intro d once
  unfold orderedDispatch chargeDirectory
  rw [PMF.map_comp]
  rfl

theorem ordered_dispatch_keys {n b : ℕ} (hb : 1<b) (A : Labeled n) (s : OrderedDirectory b A.core.State)
    (x : Record n) (resident : A.core.State → ℕ) (initial : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State)) :
    ∀z∈(orderedDispatch hb A s x resident initial advance).support,
      z.value.keys=(serialUpdate b s.keys s.maximum x).result.keys ∧
        z.value.maximum=(serialUpdate b s.keys s.maximum x).result.maximum := by
  intro z hz
  obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
  exact ⟨rfl,rfl⟩

theorem ordered_dispatch_law {n b : ℕ} (hb : 1<b) (A : Labeled n) (s : OrderedDirectory b A.core.State)
    (x : Record n) (resident : A.core.State → ℕ) (initial : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State)) :
    let d:=(serialUpdate b s.keys s.maximum x).result
    (∀k∈d.keys,(meteredKey A x s.rows d k resident initial advance).map MeteredChild.value=plainKey A x s.rows d k) →
    (orderedDispatch hb A s x resident initial advance).map (fun z=>z.value.erase)=(machine b hb A).step s.erase x := by
  intro d exactChild
  have joint:=ordered_dispatch_project hb A s x resident initial advance
  have eq:=congrArg (PMF.map MeteredChild.value) joint
  rw [PMF.map_comp] at eq
  exact eq.trans (reached_directory_law hb A x s.erase s.keys s.once rfl s.positive resident initial advance exactChild)

end MatchingPTAS.WeightBlocks
