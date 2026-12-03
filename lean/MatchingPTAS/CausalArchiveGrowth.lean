import MatchingPTAS.CausalArchiveCapacity

/-! Each price test owns one archive. The distinct edges of a group prefix
grow by at most the sum of its new slot sizes, including coincident edges
kept by several tests. The outer marker owns no frozen policy. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength OuterCut
open scoped Classical

def slotEdges {n k cap : ℕ} (b : Vector (Box (Record n) cap) k) (j : Fin k) :=
  edgeSet (b[j.val].rows.toFinset)

theorem prefix_member {n k cap : ℕ} (b : Vector (Box (Record n) cap) k) (q : ℕ) (e : Edge n) :
    e∈prefixGraph b q ↔ ∃j : Fin k,j.val<q ∧ e∈slotEdges b j := by
  constructor
  · intro yes
    obtain ⟨x,hx,rfl⟩:=mem_image.mp yes
    obtain ⟨j,earlier,bit⟩:=(before_iff _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    exact ⟨j,earlier,mem_image_of_mem _ (List.mem_toFinset.mpr (by simpa [knownTags] using bit))⟩
  · rintro ⟨j,earlier,yes⟩
    exact slot_kept b q j earlier yes

theorem archive_block {n O I D cap : ℕ} (b : Vector (Box (Record n) cap) (O*(I+1)*D))
    (o : Fin O) (s : Fin (I+1)) (A : ℕ) (sizes : ∀p : Fin D,(slotEdges b (slotID o s p)).card≤A) :
    (prefixGraph b ((epoch o s+1)*D)).card≤(prefixGraph b (epoch o s*D)).card+D*A := by
  let H:=prefixGraph b (epoch o s*D)
  let boxes:=fun p : Fin D=>slotEdges b (slotID o s p)
  have sub : prefixGraph b ((epoch o s+1)*D)⊆H∪univ.biUnion boxes := by
    intro e he
    obtain ⟨j,earlier,yes⟩:=(prefix_member _ _ _).mp he
    by_cases old : j.val<epoch o s*D
    · exact mem_union_left _ ((prefix_member _ _ _).mpr ⟨j,old,yes⟩)
    · rw [Nat.succ_mul] at earlier
      let p : Fin D:=⟨j.val-epoch o s*D,by omega⟩
      have key : slotID o s p=j := Fin.ext (by change epoch o s*D+(j.val-epoch o s*D)=j.val;omega)
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_univ _,by simpa only [boxes,key] using yes⟩)
  have bound : (univ.biUnion boxes).card≤D*A := (card_biUnion_le).trans (by
    simpa using (sum_le_sum (s:=univ) (f:=fun p=>(boxes p).card) (g:=fun _=>A) (fun p _=>sizes p)))
  exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add_left bound _)

theorem TuningInput.archive_growth {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n r cap : ℕ)
    (b : Vector (Box (Record n) cap) ((outerRounds t.gain)*(I+1)*(priceSlots W τ)))
    (noOuter : ∀o p,(slotEdges b (slotID o (0 : Fin (I+1)) p)).card=0)
    (small : ∀o (i : Fin I) p,(slotEdges b (slotID o i.succ p)).card≤(t.innerAt I o i).archive*r) :
    ∀o : Fin (outerRounds t.gain),
      (prefixGraph b (o.val*(I+1)*(priceSlots W τ))).card≤t.outerFactor I o*r ∧
      ∀i : Fin I,(prefixGraph b ((o.val*(I+1)+i.val+1)*(priceSlots W τ))).card≤t.innerFactor I o i*r := by
  let D:=priceSlots W τ
  let O:=outerRounds t.gain
  let outer:=fun o=>prefixGraph b (o*(I+1)*D)
  let inside:=fun o i=>prefixGraph b ((o*(I+1)+i+1)*D)
  have inner (o : Fin O) (beg : (outer o.val).card≤t.outerFactor I o*r) :
      ∀i,i≤I → (inside o.val i).card≤t.innerFactor I o i*r := by
    intro i
    induction i with
    | zero=>
      intro _
      have v:=archive_block b o (0:Fin (I+1)) 0 (fun p=>(noOuter o p).le)
      simp only [epoch,Fin.val_zero,Nat.add_zero,Nat.mul_zero] at v
      exact v.trans beg
    | succ i ih=>
      intro hi
      let j : Fin I:=⟨i,hi⟩
      have v:=archive_block b o j.succ ((t.innerAt I o j).archive*r) (small o j)
      have prev:=ih (by omega)
      rw [t.next_inner,Nat.add_mul,Nat.mul_assoc]
      exact v.trans (Nat.add_le_add_right prev _)
  have total (j : ℕ) (valid : j≤O) : (outer j).card≤t.outerFactor I j*r := by
    induction j with
    | zero=>simp [outer,prefix_zero]
    | succ j ih=>
      let o : Fin O:=⟨j,valid⟩
      have v:=inner o (ih (by omega)) I le_rfl
      change (prefixGraph b ((j+1)*(I+1)*D)).card≤_
      rw [Nat.succ_mul j,t.next_outer]
      simpa only [inside,o,Nat.add_assoc] using v
  intro o
  have best:=total o.val o.isLt.le
  exact ⟨best,fun i=>inner o best i i.isLt.le⟩

end MatchingPTAS.CausalCall
