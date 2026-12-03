import MatchingPTAS.WeightRoutedStorage
import MatchingPTAS.WeightRouterTables
import MatchingPTAS.WeightLifetimeInputs

/-! A successful search in the physical directory returns a state reached
on the actual integer substream of that weight block. A successful receipt
belongs to that same bounded-integer graph, even at the last arrival before
retirement. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open WeightSparseBank Resources Resources.Serial UnknownLength Finset

def keyInput {n b : ℕ} (k : Key b) (xs : List (Record n)) : List (Record n) :=
  (xs.filter (fun x=>decide (k∈hits b x))).map (reweight b k.1 k.2)

theorem stored_key_input {n b : ℕ} (A : Labeled n) (xs : List (Record n))
    (s : State (Key b) A.core.State) (live : s∈(run (rules n b) A.core.start (step A) xs).support)
    (old : List (Key b)) (keys : old.toFinset=s.layout.keys) (k : Key b) (z : A.core.State)
    (found : (lookupKey k (materialize s old (fun _ h=>keys ▸ List.mem_toFinset.mpr h))).result=some z) :
    z∈(A.core.read A.core.start (keyInput k xs)).support := by
  rw [lookupKey_eq,materialize_lookup s old keys k] at found
  split at found
  next hk=>
    have eq:=Option.some.inj found
    rw [←eq]
    have shapeEq:=shape_law (rules n b) A.core.start (step A) xs s live
    have on:=((live_spec xs k).mp (shapeEq ▸ hk)).1
    change s.values _∈(A.core.read A.core.start ((xs.filter (fun x=>decide (k∈hits b x))).map _)).support
    rw [←key_read_actual A k xs,←full_subsequence (rules n b) A.core.start (step A) xs k on]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨s,live,by simp [locate,hk]⟩
  next=>contradiction

theorem integer_key_label {n b : ℕ} (hb : 1<b) (G : GraphInput n) (k : Key b) (x : Record n)
    (source : x∈G.records) (hit : k∈hits b x) :
    GoodLabel (input G b k.1 k.2) (b^b) (reweight b k.1 k.2 x) := by
  have present : reweight b k.1 k.2 x∈(input G b k.1 k.2).records:=by
    rw [input_records]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨source,(mem_hits ..).mp hit⟩,rfl⟩
  obtain ⟨he,weight⟩:=((input G b k.1 k.2).mem_records _).mp present
  obtain ⟨_,bound,_⟩:=integer_bounds G hb k.1 k.2 x.edge he
  have den : 1<2^(b^b):=Nat.one_lt_two_pow (pow_ne_zero b (by omega : b≠0))
  refine ⟨present,?_⟩
  have integer : (reweight b k.1 k.2 x).weight=(units b k.1 k.2 (G.w x.edge):ℚ):=weight
  simp only [recordBound,integer]
  simpa [Fits] using And.intro (bound.trans_le (b^b).lt_two_pow_self.le) den

theorem key_input_source {n b : ℕ} (hb : 1<b) (G : GraphInput n) (k : Key b)
    (xs : List (Record n)) (source : ∀x∈xs,x∈G.records) :
    (keyInput k xs).length≤xs.length ∧
      ∀r∈keyInput k xs,GoodLabel (input G b k.1 k.2) (b^b) r := by
  refine ⟨by simpa [keyInput] using (List.length_filter_le (fun x=>decide (k∈hits b x)) xs),?_⟩
  intro r hr
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hr
  obtain ⟨old,hit⟩:=List.mem_filter.mp hx
  exact integer_key_label hb G k x (source x old) (of_decide_eq_true hit)

theorem forwarded_key_input {n b : ℕ} (hb : 1<b) (G : GraphInput n) (old : List (Key b)) (once : old.Nodup)
    (high : ℚ) (positive : 0≤high) (x : Record n) (source : x∈G.records) (k : Key b) (z : ℕ)
    (found : (lookupKey k (serialUpdate b old high x).result.forwarded).result=some z) :
    inputWithUnits x z=reweight b k.1 k.2 x ∧ GoodLabel (input G b k.1 k.2) (b^b) (inputWithUnits x z) := by
  rw [lookupKey_eq] at found
  obtain ⟨p,q,split,_⟩:=List.lookup_eq_some_iff.mp found
  have mem : (k,z)∈(serialUpdate b old high x).result.forwarded:=
    split ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨_,hit,rfl⟩:=((update_spec hb old once high positive x).2.2.2.1 k z).mp mem
  have same : inputWithUnits x (units b k.1 k.2 x.weight)=reweight b k.1 k.2 x:=by
    unfold inputWithUnits reweight
    congr 2
    exact_mod_cast max_eq_right (show 1≤units b k.1 k.2 x.weight from le_max_left ..)
  exact ⟨same,same ▸ integer_key_label hb G k x source hit⟩

end MatchingPTAS.WeightBlocks
