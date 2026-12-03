import MatchingPTAS.CausalCallVotes
import MatchingPTAS.ResourceKnownController

/-! Concrete H/K routing in a known-length copy. In each outer round the
first group is reserved for its persistent endpoint censor. Each inner
round then receives its own consecutive group of price tests. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b O I D : ℕ}

def beforeHit (c : ℕ) (v : Vector Bool k) : Bool :=
  decide (∃j : Fin k,j.val<c ∧ v[j.val])

theorem before_iff (c : ℕ) (v : Vector Bool k) : beforeHit c v ↔ ∃j : Fin k,j.val<c ∧ v[j.val] := by
  simp [beforeHit]

theorem before_agrees (c : ℕ) (p q : Vector Bool k) (bits : bitAgree c p q) : beforeHit c p=beforeHit c q := by
  unfold beforeHit
  apply decide_eq_decide.mpr;apply exists_congr;intro i
  constructor <;> intro h
  · exact ⟨h.1,(bits i h.1) ▸ h.2⟩
  · exact ⟨h.1,(bits i h.1).symm ▸ h.2⟩

theorem before_mono (c d : ℕ) (le : c≤d) (p : Vector Bool k) (h : beforeHit c p) : beforeHit d p := by
  obtain ⟨j,hj,v⟩ := (before_iff _ _).1 h
  exact (before_iff _ _).2 ⟨j,hj.trans_le le,v⟩

def startSlot (D : ℕ) (j : Fin k) : Fin k := ⟨j.val/D*D,(Nat.div_mul_le_self _ _).trans_lt j.isLt⟩

def configured (D : ℕ) (base : CopyCode n k cap b)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool) : CopyCode n k cap b :=
  { base with
    group := startSlot D
    ref := fun g bits _=>beforeHit g.val bits
    candidate := fun colors j bits x=>(!beforeHit (startSlot D j).val bits) && pub colors j x }

theorem configured_earlier (D : ℕ) (base : CopyCode n k cap b)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool) (colors) :
    readsEarlier ((configured D base pub).candidate colors) := by
  intro j p q x eq
  have h := before_agrees (startSlot D j).val p q (fun i hi=>eq i (hi.trans_le (Nat.div_mul_le_self _ _)))
  simp [configured,h]

def epoch (o : Fin O) (s : Fin (I+1)) := o.val*(I+1)+s.val

private theorem epoch_lt (o : Fin O) (s : Fin (I+1)) : epoch o s < O*(I+1) := by
  calc
    epoch o s < (o.val+1)*(I+1) := by simpa [epoch,Nat.add_mul] using Nat.add_lt_add_left s.isLt (o.val*(I+1))
    _ ≤ _ := Nat.mul_le_mul_right _ o.isLt

def slotID (o : Fin O) (s : Fin (I+1)) (t : Fin D) : Fin (O*(I+1)*D) :=
  ⟨epoch o s*D+t.val,calc
    epoch o s*D+t.val < (epoch o s+1)*D := by simp [Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (epoch_lt o s)⟩

def groupID (positive : 0<D) (o : Fin O) (s : Fin (I+1)) := slotID o s (⟨0,positive⟩ : Fin D)

theorem chronological_groups (pos : 0<D) (o : Fin O) (s : Fin (I+1)) (t : Fin D) :
    startSlot D (slotID o s t)=groupID pos o s := by
  apply Fin.ext
  change (epoch o s*D+t.val)/D*D=epoch o s*D+0
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt t.isLt]
  simp

theorem period_order (pos : 0<D) (o : Fin O) (j : Fin I) (t : Fin D) :
    (groupID pos o (0 : Fin (I+1))).val < (groupID pos o j.succ).val ∧
    (groupID pos o j.succ).val ≤ (slotID o j.succ t).val := by
  constructor
  · change (o.val*(I+1)+0)*D+0 < (o.val*(I+1)+(j.val+1))*D+0
    simp only [Nat.add_zero]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (by omega)) pos
  · change epoch o j.succ*D+0≤epoch o j.succ*D+t.val;omega

/-- The exact past and future original records belonging to a prefix of
old groups. This can describe either the outer graph H or the inner K. -/
def tagged (b : Vector (Box (Record n) cap) k) (votes : Record n→Vector Bool k) (c : ℕ) (U : Finset (Record n)) :=
  (maskRows b (fun mask _=>beforeHit c mask)).toFinset ∪ U.filter (fun x=>beforeHit c (votes x))

theorem tagged_mono (b : Vector (Box (Record n) cap) k) (votes : Record n→Vector Bool k) (c d : ℕ)
    (h : c≤d) (U : Finset (Record n)) : tagged b votes c U ⊆ tagged b votes d U := by
  intro x hx
  rcases mem_union.mp hx with old | future
  · apply mem_union_left _;simp only [List.mem_toFinset,maskRows,List.mem_filter] at old ⊢
    exact ⟨old.1,before_mono c d h _ old.2⟩
  · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp future).1,before_mono c d h _ (mem_filter.mp future).2⟩)

theorem tagged_history (b : Vector (Box (Record n) cap) k) (votes : Record n→Vector Bool k) (c : ℕ)
    (q tail : List (Record n)) (size : fits (votesOf votes) (bankOf b) q)
    (unseen : ∀x∈q,x∉sourceRows b) :
    tagged (advance b votes q) votes c tail.toFinset=tagged b votes c (q++tail).toFinset := by
  apply exact_mask_full b votes q tail size unseen
  intro x good
  obtain ⟨i,_,yes⟩ := (before_iff _ _).mp good
  exact ⟨i,yes⟩

theorem outer_within_inner (pos : 0<D) (o : Fin O) (j : Fin I)
    (b : Vector (Box (Record n) cap) (O*(I+1)*D)) (votes : Record n→Vector Bool (O*(I+1)*D))
    (U : Finset (Record n)) :
    tagged b votes (groupID pos o (0 : Fin (I+1))).val U ⊆ tagged b votes (groupID pos o j.succ).val U :=
  tagged_mono _ _ _ _ (period_order pos o j ⟨0,pos⟩).1.le _

/-- These are literally the two lists and predicates used by the
known-length controller, evaluated on the same original-label mask. -/
theorem physical_reference (D : ℕ) (base : CopyCode n k cap b)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool) (state : Frame n k cap b)
    (g : Fin k) (votes : Record n→Vector Bool k) (U : Finset (Record n)) :
    let cfg:=configured D base pub
    (visible cfg state g).toFinset ∪ U.filter (fun x=>cfg.ref g (votes x) x)=tagged state.boxes votes g.val U := rfl

theorem physical_candidates (D : ℕ) (base : CopyCode n k cap b)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool) (state : Frame n k cap b) (j : Fin k)
    (votes : Record n→Vector Bool k) (U : Finset (Record n)) (unseen : ∀x∈U,x∉sourceRows state.boxes) :
    U.filter (fun x=>(configured D base pub).candidate state.colors j (votes x) x)=
      (U \ tagged state.boxes votes (startSlot D j).val U).filter (fun x=>pub state.colors j x) := by
  ext x
  by_cases hx : x∈U
  · have absent := unseen x hx
    simp [hx,configured,tagged,maskRows,absent]
  · simp [hx]

theorem mask_on_reference (b : Vector (Box (Record n) cap) k) (votes : Record n→Vector Bool k) (c d : ℕ)
    (small : c≤d) (U : Finset (Record n)) :
    tagged b votes d U ∩ tagged b votes c U=tagged b votes c U :=
  inter_eq_right.mpr (tagged_mono b votes c d small U)

theorem freeze_preserves (D : ℕ) (base : CopyCode n k cap b)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool) (state : Frame n k cap b)
    (g : Fin k) (stages : ℕ) (t u : Fin k→Bool) (tapes : ∀j : Fin k,j.val<g.val→t j=u j) (x : Record n) :
    let cfg:=configured D base pub
    let new:=groupMap cfg g state.policies (fun j _=>frozenStatus state.scratch[j.val] stages)
    bitAgree g.val (voteBits (cfg.candidate state.colors) state.policies x t)
      (voteBits (cfg.candidate state.colors) new x u) := by
  intro cfg new
  apply persistent_votes _ (configured_earlier D base pub _) _ _ _ _ _ _ tapes
  intro i hi
  have ne : cfg.group i≠g := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val/D*D=g.val at h
    have le := Nat.div_mul_le_self i.val D
    omega
  simp [new,groupMap,ne]

end MatchingPTAS.CausalCall
