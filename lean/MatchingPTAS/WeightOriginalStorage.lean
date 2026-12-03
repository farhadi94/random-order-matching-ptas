import MatchingPTAS.WeightOriginalStream
import MatchingPTAS.SmallBranchSpace
import MatchingPTAS.ResourceClockSpace

/-! Add an injective encoding for the original-weight table to the
existing encoding of all reachable states of a one-pass machine. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Finset UnknownLength
variable {n b : ℕ}

theorem keep_original_storage (A : OnePass n) (keep : A.State → Finset (Edge n))
    (packet : A.State → Packet b n) (empty : ∀s∈A.start.support,keep s=∅)
    (grow : ∀s x t,t∈(A.step s x).support → keep t⊆insert x.edge (keep s))
    (B m cap v bits : ℕ) (ids : n≤2^v)
    (area : ∀xs : List (Record n),xs.length≤m → ∀s∈(A.read A.start xs).support,(keep s).card≤cap)
    (core : InputStates A B m ↪ Fin (2^bits)) :
    Nonempty (InputStates (keepOriginal A keep packet) B m ↪ Fin (2^(bits+((v+v)+(B+B)+1)*cap))) := by
  let M:=keepOriginal A keep packet
  let rowCode : Codec (SmallRecord n B) ((v+v)+(B+B)):=⟨packRecord ids,packRecord_injective ids⟩
  let lines:=boundedListCodec rowCode cap
  have source (s : InputStates M B m) : ∃xs : List (Record n), xs.length≤m ∧
      (∀x∈xs,recordBound B x) ∧ s.val.1∈(A.read A.start xs).support ∧ s.val∈(M.read M.start xs).support:=by
    obtain ⟨xs,size,fit,seen⟩:=s.property
    refine ⟨xs,size,fit,?_,seen⟩
    rw [←keep_original_projects A keep packet xs]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s.val,seen,rfl⟩
  let original (s : InputStates M B m) : InputStates A B m:=⟨s.val.1,by
    obtain ⟨xs,size,fit,project,_⟩:=source s
    exact ⟨xs,size,fit,project⟩⟩
  have rows (s : InputStates M B m) :
      (∀x∈s.val.2,recordBound B x) ∧ s.val.2.length≤cap:=by
    obtain ⟨xs,size,fit,coreSeen,both⟩:=source s
    obtain ⟨_,sound,_,card⟩:=keep_original_invariant A keep packet empty grow (recordBound B) xs fit s.val both
    exact ⟨sound,card.trans (area xs size s.val.1 coreSeen)⟩
  let table (s : InputStates M B m) : {xs : List (SmallRecord n B) // xs.length≤cap}:=
    ⟨s.val.2.attachWith (recordBound B) (rows s).1,(List.length_attachWith (H:=(rows s).1)).le.trans (rows s).2⟩
  refine ⟨⟨fun s=>pack₂ (core (original s)) (lines.put (table s)),?_⟩⟩
  intro s t eq
  obtain ⟨one,two⟩:=pack₂_inj eq
  have states : s.val.1=t.val.1:=congrArg Subtype.val (core.injective one)
  have lists:=congrArg (fun l : {xs : List (SmallRecord n B) // xs.length≤cap}=>l.val.map Subtype.val) (lines.inj two)
  have raw : s.val.2=t.val.2:=(List.attachWith_map_subtype_val (rows s).1).symm.trans (lists.trans (List.attachWith_map_subtype_val (rows t).1))
  exact Subtype.ext (Prod.ext states raw)

end MatchingPTAS.WeightBlocks
