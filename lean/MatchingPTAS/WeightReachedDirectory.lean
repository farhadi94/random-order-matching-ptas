import MatchingPTAS.WeightRouterChildResources

/-! Refine directory dispatch on its actual inputs. A child transition only
needs to agree with the reference transition when the old handle exists, or
when that child has just returned from initialization. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open WeightSparseBank UnknownLength Resources

def plainKey {n b : ℕ} (A : Labeled n) (x : Record n) (rows : List (Key b×A.core.State))
    (d : BankUpdate b) (k : Key b) :=
  let p:=match (lookupKey k rows).result with
    | none=>A.core.start | some z=>PMF.pure z
  match (lookupKey k d.forwarded).result with
    | none=>p | some val=>p.bind (fun s=>A.core.step s (inputWithUnits x val))

theorem reached_key_law {n b : ℕ} (A : Labeled n) (x : Record n) (rows : List (Key b×A.core.State))
    (d : BankUpdate b) (k : Key b) (resident : A.core.State → ℕ) (start : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (initial : start.map MeteredChild.value=A.core.start)
    (birth : ∀z,(lookupKey k rows).result=none → (lookupKey k d.forwarded).result=some z →
      ∀s∈A.core.start.support,(advance s (inputWithUnits x z)).map MeteredChild.value=A.core.step s (inputWithUnits x z))
    (update : ∀s z,(lookupKey k rows).result=some s → (lookupKey k d.forwarded).result=some z →
      (advance s (inputWithUnits x z)).map MeteredChild.value=A.core.step s (inputWithUnits x z)) :
    (meteredKey A x rows d k resident start advance).map MeteredChild.value=plainKey A x rows d k := by
  cases before:(lookupKey k rows).result with
  | none=>
    cases got:(lookupKey k d.forwarded).result with
    | none=>simpa [plainKey,meteredKey,before,got] using initial
    | some z=>
      simp only [meteredKey,plainKey,before,got,child_then_law,initial]
      exact on_support_public _ _ _ (birth z before got)
  | some s=>
    cases got:(lookupKey k d.forwarded).result with
    | none=>simp [meteredKey,plainKey,before,got,PMF.pure_map]
    | some z=>simpa [meteredKey,plainKey,before,got,child_then_law,PMF.pure_map] using update s z before got

theorem reached_directory_law {n b : ℕ} (hb : 1<b) (A : Labeled n) (x : Record n)
    (s : State (Key b) A.core.State) (old : List (Key b)) (unique : old.Nodup)
    (keys : old.toFinset=s.layout.keys) (positive : 0≤s.layout.maximum) (resident : A.core.State → ℕ)
    (start : PMF (MeteredChild A.core.State)) (advance : A.core.State → Record n → PMF (MeteredChild A.core.State)) :
    let rows:=materialize s old (fun _ h=>keys ▸ List.mem_toFinset.mpr h)
    let d:=(serialUpdate b old s.layout.maximum x).result
    let once:=(update_spec hb old unique s.layout.maximum positive x).2.2.1
    (∀k∈d.keys,(meteredKey A x rows d k resident start advance).map MeteredChild.value=plainKey A x rows d k) →
    (chargeDirectory A x rows d once resident start advance).map MeteredChild.value=(machine b hb A).step s x := by
  intro rows d once law
  rw [←searched_update hb A s old unique keys positive x]
  let child:=fun k : d.keys.toFinset=>meteredKey A x rows d k.val resident start advance
  let family:=meteredOn d.keys once child
  let next:=fun v=>(⟨⟨d.maximum,d.keys.toFinset⟩,v⟩ : State (Key b) A.core.State)
  change (family.map (fun r=>(⟨next r.value,r.stored,r.work,r.peak⟩ : MeteredChild _))).map MeteredChild.value=_
  rw [PMF.map_comp]
  change family.map (next ∘ MeteredChild.value)=_
  rw [←PMF.map_comp,metered_on_law]
  have each (k : d.keys.toFinset) : (child k).map MeteredChild.value=plainKey A x rows d k.val:=
    law k.val (List.mem_toFinset.mp k.property)
  simp_rw [each]
  rfl

end MatchingPTAS.WeightBlocks
