import MatchingPTAS.WeightRouterEOFLabelCost
import MatchingPTAS.WeightRouterEOFFairRows

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n v : ℕ}

theorem materialized_child_cost (ids:n≤2^v) (B:ℕ) (xs:List (Record n)) (es:List (Edge n))
    (fit:∀x∈xs,recordBound B x) (noMore:es.length≤xs.length) :
    let z:=lookupSelected ids B xs es
    z.result=chosenRows xs es.toFinset ∧ z.result.length≤xs.length ∧
    z.gates≤xs.length^2*(12*v+6*B+9) := by
  intro z
  have correct:=lookup_selected ids B xs es fit
  have leX:xs.length≤xs.length^2:=by cases k:xs.length <;> simp [Nat.succ_eq_add_one] <;> nlinarith
  have size:z.result.length≤xs.length:=by
    rw [show z.result=_ from correct.1]
    exact ((List.dedup_sublist ..).length_le).trans (List.length_filter_le _ _)
  refine ⟨correct.1,size,correct.2.trans ?_⟩
  calc
    _≤xs.length*(xs.length*(6*v+2)+1)+xs.length^2*(6*v+6*B+6):=by gcongr
    _≤xs.length^2*(12*v+6*B+9):=by ring_nf;omega

theorem materialized_on_subset (ids:n≤2^v) (B:ℕ) (xs:List (Record n)) (es:List (Edge n))
    (fit:∀x∈xs,recordBound B x) (ordered:es.Nodup) (subset:es.toFinset⊆(xs.map Record.edge).toFinset) :
    let z:=lookupSelected ids B xs es
    z.result=chosenRows xs es.toFinset ∧ z.result.length≤xs.length ∧
      z.gates≤xs.length^2*(12*v+6*B+9) := by
  apply materialized_child_cost ids B xs es fit
  rw [←List.toFinset_card_of_nodup ordered]
  exact (Finset.card_le_card subset).trans ((List.toFinset_card_le _).trans_eq (List.length_map ..))

theorem child_input_precision {b:ℕ} (hb:1<b) (G:GraphInput n) (k:Key b) (x:Record n)
    (member:x∈(input G b k.1 k.2).records) : recordBound (indexBits (b^b)) x := by
  obtain ⟨he,weight⟩:=((input G b k.1 k.2).mem_records x).mp member
  let z:=units b k.1 k.2 (G.w x.edge)
  change x.weight=(z:ℚ) at weight
  have small:z<b^b:=(integer_bounds G hb k.1 k.2 x.edge he).2.1
  have fit:z<2^indexBits (b^b):=small.trans (Nat.lt_pow_succ_log_self (b:=2) (by decide) (b^b))
  have one:1<2^indexBits (b^b):=Nat.one_lt_two_pow (by unfold indexBits;omega)
  unfold recordBound Fits
  rw [weight];simpa using And.intro fit one

theorem integer_child_selection {b:ℕ} (hb:1<b) (G:GraphInput n) (k:Key b) (ids:n≤2^v)
    (xs:List (Record n)) (es:List (Edge n)) (source:∀x∈xs,x∈(input G b k.1 k.2).records)
    (ordered:es.Nodup) (subset:es.toFinset⊆(xs.map Record.edge).toFinset) :
    let z:=lookupSelected ids (indexBits (b^b)) xs es
    z.result=chosenRows xs es.toFinset ∧ z.result.length≤xs.length ∧
      z.gates≤xs.length^2*(12*v+6*indexBits (b^b)+9) :=
  materialized_on_subset ids _ xs es (fun x hx=>child_input_precision hb G k x (source x hx)) ordered subset

def selectedWork (ids:n≤2^v) (B:ℕ) (jobs:List (List (Record n) × List (Edge n))) :=
  (jobs.map (fun p=>(lookupSelected ids B p.1 p.2).gates)).sum

theorem all_child_selection (ids:n≤2^v) (B:ℕ) (jobs:List (List (Record n) × List (Edge n)))
    (fit:∀p∈jobs,∀x∈p.1,recordBound B x) (noMore:∀p∈jobs,p.2.length≤p.1.length) :
    selectedWork ids B jobs ≤ ((jobs.map (fun p=>p.1.length)).sum)^2*(12*v+6*B+9) := by
  induction jobs with
  | nil=>simp [selectedWork]
  | cons p ps ih=>
    have tail:=ih (fun j h=>fit j (List.mem_cons_of_mem _ h)) (fun j h=>noMore j (List.mem_cons_of_mem _ h))
    have head:=(materialized_child_cost ids B p.1 p.2 (fit p List.mem_cons_self) (noMore p List.mem_cons_self)).2.2
    change (lookupSelected ids B p.1 p.2).gates+selectedWork ids B ps≤_
    apply (Nat.add_le_add head tail).trans
    simp only [List.map_cons,List.sum_cons,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [add_sq];omega

end MatchingPTAS.WeightBlocks
