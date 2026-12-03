import MatchingPTAS.SamplingCapacitySets
import MatchingPTAS.CausalPriorSize

/-! The tuned per-slot bounds imply the correct sparse-graph size at
every group, even when later slots have not received their policies. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength OuterCut
open scoped Classical
variable {n k cap : ℕ}

def recordsAsBoxes (sets : Fin k→Finset (Record n)) : Vector (Box (Record n) (∑j, (sets j).card)) k :=
  Vector.ofFn (fun j=>.live (sets j).toList (by simp;exact single_le_sum (f:=fun u=>(sets u).card) (fun _ _=>Nat.zero_le _) (mem_univ j)))

theorem sets_as_graph (sets : Fin k→Finset (Record n)) (j : Fin k) :
    slotEdges (recordsAsBoxes sets) j=edgeSet (sets j) := by simp [slotEdges,recordsAsBoxes,Box.rows]

theorem named_records_card (G : GraphInput n) (S : Finset (Record n)) (orig : S⊆G.records) :
    (edgeSet S).card=S.card:=card_image_of_injOn (fun _ h _ h' eq=>record_injective G (orig h) (orig h') eq)

theorem represented_prefix (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k)
    (U : Finset (Record n)) (q : ℕ) :
    prefixGraph (recordsAsBoxes (slotRecords B v U)) q=edgeSet (tagged B v q U) := by
  ext e
  rw [prefix_member,tagged_as_slots]
  simp only [edgeSet,mem_image,mem_biUnion,mem_filter,mem_univ,true_and,sets_as_graph]
  constructor
  · rintro ⟨j,hj,x,hx,rfl⟩;exact ⟨x,⟨j,hj,hx⟩,rfl⟩
  · rintro ⟨x,⟨j,hj,hx⟩,rfl⟩;exact ⟨j,hj,x,hx,rfl⟩

theorem TuningInput.remaining_sparse {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n r cap : ℕ)
    (B : Vector (Box (Record n) cap) ((outerRounds t.gain)*(I+1)*(priceSlots W τ)))
    (v : Record n→Vector Bool ((outerRounds t.gain)*(I+1)*(priceSlots W τ)))
    (U : Finset (Record n)) (G : GraphInput n) (o : Fin (outerRounds t.gain)) (s : Fin (I+1)) :
    let q:=epoch o s*priceSlots W τ
    (∀j,slotRecords B v U j⊆G.records) →
    (∀u p,(slotID u (0:Fin (I+1)) p).val<q → (slotRecords B v U (slotID u 0 p)).card=0) →
    (∀u (i : Fin I) p,(slotID u i.succ p).val<q → (slotRecords B v U (slotID u i.succ p)).card≤(t.innerAt I u i).archive*r) →
    (tagged B v q U).card≤t.innerFactor I o (s.val-1)*r := by
  intro q orig empty each
  have card (j) : (slotEdges (recordsAsBoxes (slotRecords B v U)) j).card=(slotRecords B v U j).card:=by rw [sets_as_graph,named_records_card G _ (orig j)]
  have eq:=t.archive_so_far I n r _ (recordsAsBoxes (slotRecords B v U)) o s
    (by intro u p h;rw [card];exact empty u p h)
    (by intro u i p h;rw [card];exact each u i p h)
  have subset : tagged B v q U⊆G.records:=by
    rw [tagged_as_slots];intro x h
    obtain ⟨j,_,y⟩:=mem_biUnion.mp h;exact orig j y
  rw [represented_prefix,named_records_card G _ subset] at eq
  exact eq

end MatchingPTAS.CausalCall
