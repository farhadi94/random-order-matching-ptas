import MatchingPTAS.ResourceCodecs
import MatchingPTAS.UnknownLengthMachine

/-! A bit encoding of the running unknown-length machine on any bounded
input prefix. Each completed branch occupies exactly its fixed-copy budget. -/
namespace MatchingPTAS.UnknownLength
open Resources
variable {n d : ℕ} (A : Fin d → OnePass n) (N : Fin d → ℕ) (cap B m : ℕ)

def PrefixReach := {s : BankState A // ∃q : List (Record n),q.length≤m ∧
    (∀x∈q,recordBound B x) ∧ s∈(bankRead A N cap q).support}

def BranchReach (i : Fin d) := {v : (A i).State // ∃q : List (Record n),q.length≤m ∧
    (∀x∈q,recordBound B x) ∧ v∈((A i).read (A i).start q).support}

variable {A N cap B m}
private theorem projection (s : PrefixReach A N cap B m) (i : Fin d) :
    ∃q : List (Record n),q.length≤m ∧ (∀x∈q,recordBound B x) ∧ s.val.branch i∈((A i).read (A i).start q).support := by
  obtain ⟨q,len,all,hs⟩ := s.property
  let branch := fun (_ : ℕ) (_ : List (Record n)) (v : (A i).State) => PMF.pure v
  have eq := bank_coordinate A N cap q i branch
  simp only [branch,PMF.bind_pure] at eq
  refine ⟨q.take (N i),(by simpa [List.length_take] using (min_le_right (N i) q.length).trans len),fun x hx => all x (List.mem_of_mem_take hx),?_⟩
  rw [←eq];exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨s.val,hs,by simp⟩

private def compactBranch (s : PrefixReach A N cap B m) (i : Fin d) : BranchReach A B m i :=
  ⟨s.val.branch i,projection s i⟩

private theorem prefixFields (s : PrefixReach A N cap B m) :
    s.val.count≤m ∧ s.val.buf.length≤cap ∧ ∀x∈s.val.buf,recordBound B x := by
  obtain ⟨q,len,all,hs⟩ := s.property
  obtain ⟨clock,buffer⟩ := bank_shape A N cap q s.val hs
  rw [clock,buffer];exact ⟨len,by simp,fun x hx => all x (List.mem_of_mem_take hx)⟩

private def prefixBuffer (s : PrefixReach A N cap B m) : Box (SmallRecord n B) cap :=
  (.live (s.val.buf.attachWith _ (prefixFields s).2.2) ((List.length_attachWith (H:=(prefixFields s).2.2)).le.trans (prefixFields s).2.1))

private theorem recoverBuffer (s : PrefixReach A N cap B m) :
    (prefixBuffer s).rows.map Subtype.val=s.val.buf := by
  exact List.attachWith_map_subtype_val _

theorem prefix_bank_encoding {v w q : ℕ} (labels : n≤2^v) (clock : m<2^q)
    (c : ∀i,BranchReach A B m i ↪ Fin (2^w)) :
    Nonempty (PrefixReach A N cap B m ↪ Fin (2^((q+(1+((v+v)+(B+B)+1)*cap))+w*d))) := by
  let fmt := ((wordCodec q).pair (boxCodec labels B cap)).pair ((wordCodec w).vec d)
  let data (s : PrefixReach A N cap B m) :=
    (((⟨s.val.count,(prefixFields s).1.trans_lt clock⟩ : Fin (2^q)),prefixBuffer s),
      Vector.ofFn (fun i => c i (compactBranch s i)))
  refine ⟨⟨fun s => fmt.put (data s),?_⟩⟩
  intro s t h
  have eq := fmt.inj h
  have cnt : s.val.count=t.val.count := congrArg (fun x => x.1.1.val) eq
  have buf := congrArg (fun x => x.1.2.rows.map Subtype.val) eq
  change (prefixBuffer s).rows.map Subtype.val=(prefixBuffer t).rows.map Subtype.val at buf
  rw [recoverBuffer,recoverBuffer] at buf
  have branches : s.val.branch=t.val.branch := by
    funext i
    have j := congrArg (fun x => x.2[i.val]) eq
    have same : c i (compactBranch s i)=c i (compactBranch t i) := by simpa [data] using j
    exact congrArg Subtype.val ((c i).injective same)
  apply Subtype.ext
  obtain ⟨⟨k,z,f⟩,hs⟩ := s;obtain ⟨⟨j,y,g⟩,ht⟩ := t
  dsimp at cnt buf branches;subst j;subst y;subst g;rfl

end MatchingPTAS.UnknownLength
