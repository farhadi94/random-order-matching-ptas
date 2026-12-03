import MatchingPTAS.WeightCompactKeys

/-! Encoding the full sparse bank on every supported input prefix. Each
inner state is charged only for its own filtered subsequence. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open WeightSparseBank Resources Finset
open scoped Classical
variable {n b B w N : ℕ} {σ : Type}
variable (init : PMF σ) (step : Key b → σ → Record n → PMF σ)

def ReachBank (B N : ℕ) := {s : State (Key b) σ // ∃q : List (Record n),
  q.length≤N ∧ (∀x∈q,recordBound B x) ∧ s∈(run (rules n b) init step q).support}

def ReachKey (B N : ℕ) (k : Key b) := {v : σ // ∃q : List (Record n),
  q.length≤N ∧ (∀x∈q,recordBound B x) ∧ v∈(readKey (rules n b) init step k q).support}

variable {init step}
private theorem key_support (s : ReachBank init step B N) (k : s.val.layout.keys) :
    ∃q : List (Record n), q.length≤N ∧ (∀x∈q,recordBound B x) ∧ s.val.values k∈(readKey (rules n b) init step k.val q).support := by
  obtain ⟨q,len,all,hq⟩ := s.property
  have layout := shape_law (rules n b) init step q s.val hq
  have member : k.val∈(shape (rules n b) q).keys := layout ▸ k.property
  refine ⟨q,len,all,?_⟩
  rw [←full_subsequence (rules n b) init step q k.val ((live_spec q k.val).mp member).1]
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨s.val,hq,?_⟩
  simp [locate,k.property]

private def boundedAddress (hb : 1<b) (s : ReachBank init step B N) (k : s.val.layout.keys) : BoundedKey b B := by
  refine ⟨k.val,?_⟩
  obtain ⟨q,_,all,h⟩ := s.property
  exact live_exponent_precision B hb q all k.val (shape_law _ _ _ q _ h ▸ k.property)

private def boundValue (s : ReachBank init step B N) (k : s.val.layout.keys) : ReachKey init step B N k.val :=
  ⟨s.val.values k,key_support s k⟩

private def entry (hb : 1<b) (c : ∀k,ReachKey init step B N k ↪ Fin (2^w))
    (s : ReachBank init step B N) (k : s.val.layout.keys) : BoundedKey b B × Fin (2^w) :=
  (boundedAddress hb s k, c k.val (boundValue s k))

private def table (hb : 1<b) (c : ∀k,ReachKey init step B N k ↪ Fin (2^w)) (s : ReachBank init step B N) :=
  s.val.layout.keys.attach.image (entry hb c s)

private theorem tableSize (hn : 0<n) (hb : 1<b) (c : ∀k,ReachKey init step B N k ↪ Fin (2^w)) (s : ReachBank init step B N) :
    (table hb c s).card≤b*(b+Nat.log b n+1) := by
  obtain ⟨q,_,_,h⟩ := s.property
  apply card_image_le.trans
  rw [card_attach,shape_law _ _ _ _ _ h]
  exact prefix_count hn hb q

private def header (s : ReachBank init step B N) : NarrowQ (B+1) := by
  refine ⟨s.val.layout.maximum,?_⟩
  obtain ⟨q,_,all,h⟩ := s.property
  rw [shape_law _ _ _ _ _ h]
  exact prefix_max_precision B q all

private theorem table_entries (hb : 1<b) (c : ∀k,ReachKey init step B N k ↪ Fin (2^w))
    {s t : ReachBank init step B N} (eq : table hb c s=table hb c t) (k : s.val.layout.keys) :
    ∃h:k.val∈t.val.layout.keys, s.val.values k=t.val.values ⟨k.val,h⟩ := by
  classical
  have mem : entry hb c s k ∈ table hb c s := mem_image_of_mem _ (mem_attach _ _)
  rw [eq] at mem
  obtain ⟨j,_,id⟩ := mem_image.mp mem
  obtain ⟨u,hu⟩ := k
  obtain ⟨v,hv⟩ := j
  have same : v=u := congrArg (fun z => z.1.val) id
  subst v
  refine ⟨hv,?_⟩
  exact congrArg Subtype.val ((c u).injective (congrArg Prod.snd id)).symm

private theorem bank_ext {s t : State (Key b) σ} (head : s.layout.maximum=t.layout.maximum)
    (keys : s.layout.keys=t.layout.keys)
    (vals : ∀k hk hj,s.values ⟨k,hk⟩=t.values ⟨k,hj⟩) : s=t := by
  obtain ⟨⟨a,X⟩,f⟩ := s;obtain ⟨⟨a',Y⟩,g⟩ := t
  dsimp at head keys;subst a';subst Y
  have same : f=g := funext (fun k => vals k.val k.property k.property)
  cases same;rfl

/-- Every supported state of the arbitrary-weight bank has a common finite
encoding. The bit width includes the running rational maximum and the key
of every live copy. -/
theorem sparse_bank_encoding (hn : 0<n) (hb : 1<b)
    (c : ∀k,ReachKey init step B N k ↪ Fin (2^w)) :
    Nonempty (ReachBank init step B N ↪ Fin (2^((1+((B+1)+(B+1)))+
      (((b+(B+B+b))+w)+1)*(b*(b+Nat.log b n+1))))) := by
  let cap := b*(b+Nat.log b n+1)
  let packed := (rationalCodec (B+1)).pair (setCodec ((keyCodec B hb).pair (wordCodec w)) cap)
  let data (s : ReachBank init step B N) := (header s,(⟨table hb c s,tableSize hn hb c s⟩ :
    {A : Finset (BoundedKey b B × Fin (2^w)) // A.card≤cap}))
  refine ⟨⟨fun s => packed.put (data s),?_⟩⟩
  intro s t eq
  have ident := packed.inj eq
  have head : s.val.layout.maximum=t.val.layout.maximum := congrArg (fun z => z.1.val) ident
  have tables : table hb c s=table hb c t := congrArg (fun z => z.2.val) ident
  apply Subtype.ext;apply bank_ext head
  · ext k
    constructor
    · intro hk;exact (table_entries hb c tables ⟨k,hk⟩).elim (fun h _ => h)
    · intro hk;exact (table_entries hb c tables.symm ⟨k,hk⟩).elim (fun h _ => h)
  · intro k hk hj;exact (table_entries hb c tables ⟨k,hk⟩).choose_spec

end MatchingPTAS.WeightBlocks
