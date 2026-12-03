import MatchingPTAS.WeightRoutedArrival
import MatchingPTAS.WeightReachedDirectory

/-! Supply the bounded-integer child guarantee at every actual
weight-directory update. The integer graph used for a particular key is
fixed by the original graph, including when that key is created or retired. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Resources Resources.Serial

structure RoutedChild {n b : ℕ} (A : Labeled n) (resident : A.core.State → ℕ)
    (init : PMF (MeteredChild A.core.State)) (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (S W P : ℕ) : Prop where
  starts : init.map MeteredChild.value=A.core.start
  startCost : childLimit init S W P
  stored : ∀g : GraphInput n,IntegerInput g (b^b) → ∀xs : List (Record n), xs.length≤n*n →
    (∀x∈xs,GoodLabel g (b^b) x) → ∀s∈(A.core.read A.core.start xs).support,resident s≤S
  receives : ∀g : GraphInput n,IntegerInput g (b^b) → ∀xs : List (Record n), xs.length<n*n →
    (∀x∈xs,GoodLabel g (b^b) x) → ∀s∈(A.core.read A.core.start xs).support,∀e,GoodLabel g (b^b) e →
      (advance s e).map MeteredChild.value=A.core.step s e ∧ childLimit (advance s e) S W P

theorem routed_child_step {n b : ℕ} (hb : 1<b) (G : GraphInput n) (A : Labeled n)
    (xs : List (Record n)) (source : ∀y∈xs,y∈G.records) (room : xs.length<n*n)
    (x : Record n) (current : x∈G.records) (s : State (Key b) A.core.State)
    (live : s∈(run (rules n b) A.core.start (step A) xs).support)
    (old : List (Key b)) (once : old.Nodup) (keys : old.toFinset=s.layout.keys)
    (resident : A.core.State → ℕ) (init : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State)) (S W P : ℕ)
    (child : RoutedChild (b:=b) A resident init advance S W P) (k : Key b) :
    let rows:=materialize s old (fun _ h=>keys ▸ List.mem_toFinset.mpr h)
    let d:=(serialUpdate b old s.layout.maximum x).result
    let run:=meteredKey A x rows d k resident init advance
    run.map MeteredChild.value=plainKey A x rows d k ∧ childLimit run S (2*W) (S+P) := by
  intro rows d run
  let g:=input G b k.1 k.2
  have ints : IntegerInput g (b^b):=by
    intro e he
    obtain ⟨l,u,_⟩:=integer_bounds G hb k.1 k.2 e he
    exact ⟨_,rfl,(by omega : 1≤b).trans l,u.le⟩
  obtain ⟨len,letters⟩:=key_input_source hb G k xs source
  have small : (keyInput k xs).length<n*n:=len.trans_lt room
  have nonneg : 0≤s.layout.maximum:=by rw [shape_law _ _ _ xs s live];exact max_nonneg xs
  have good (z) (go:(lookupKey k d.forwarded).result=some z) : GoodLabel g (b^b) (inputWithUnits x z):=
    (forwarded_key_input hb G old once s.layout.maximum nonneg x current k z go).2
  have before (z) (found:(lookupKey k rows).result=some z) :=
    stored_key_input A xs s live old keys k z found
  have update (s') (z) (old':(lookupKey k rows).result=some s') (go:(lookupKey k d.forwarded).result=some z):=
    child.receives g ints _ small letters _ (before s' old') _ (good z go)
  have born (z) (go:(lookupKey k d.forwarded).result=some z) (s') (hs:s'∈A.core.start.support):=
    child.receives g ints [] (by dsimp;omega) (by simp) s' hs _ (good z go)
  constructor
  · exact reached_key_law A x rows d k resident init advance child.starts
      (fun z _ go s' hs=>(born z go s' hs).1) (fun s' z old' go=>(update s' z old' go).1)
  · exact metered_key_resources A x rows d k resident init advance S W P child.startCost
      (fun z found=>child.stored g ints _ small.le letters z (before z found))
      (fun z go a ha=>(born z go a.value (child.starts ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨a,ha,rfl⟩)).2)
      (fun s' h z go=>(update s' z h go).2)

end MatchingPTAS.WeightBlocks
