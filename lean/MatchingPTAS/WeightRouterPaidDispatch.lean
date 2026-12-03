import MatchingPTAS.WeightRouterFamilyLedger

/-! A newly created weight block is initialized before its first
forwarded record. Existing blocks retain their state between such
records. Both operations are charged in the same dispatch that
realizes the original one-pass state transition. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Resources

def followChild (a : MeteredChild α) (d : MeteredChild β) : MeteredChild β :=
  ⟨d.value,d.stored,a.work+d.work,max a.peak (a.stored+d.peak)⟩

def childThen (p : PMF (MeteredChild α)) (f : α→PMF (MeteredChild β)) :=
  p.bind (fun a=>(f a.value).map (followChild a))

theorem child_then_law (p : PMF (MeteredChild α)) (f : α→PMF (MeteredChild β)) :
    (childThen p f).map MeteredChild.value=(p.map MeteredChild.value).bind
      (fun s=>(f s).map MeteredChild.value) := by
  simp only [childThen,PMF.map_bind,PMF.map_comp,PMF.bind_map,Function.comp_def,followChild]

def meteredKey {n b : ℕ} (A : Labeled n) (x : Record n)
    (rows : List (Key b×A.core.State)) (d : BankUpdate b) (k : Key b)
    (resident : A.core.State→ℕ) (start : PMF (MeteredChild A.core.State))
    (advance : A.core.State→Record n→PMF (MeteredChild A.core.State)) :=
  let state:=match (lookupKey k rows).result with
    | none=>start
    | some s=>PMF.pure (⟨s,resident s,0,0⟩ : MeteredChild A.core.State)
  match (lookupKey k d.forwarded).result with
  | none=>state
  | some value=>childThen state (fun s=>advance s (inputWithUnits x value))

theorem metered_key_law {n b : ℕ} (A : Labeled n) (x : Record n)
    (rows : List (Key b×A.core.State)) (d : BankUpdate b) (k : Key b)
    (resident : A.core.State→ℕ) (start : PMF (MeteredChild A.core.State))
    (advance : A.core.State→Record n→PMF (MeteredChild A.core.State))
    (initial : start.map MeteredChild.value=A.core.start)
    (step : ∀s e,(advance s e).map MeteredChild.value=A.core.step s e) :
    (meteredKey A x rows d k resident start advance).map MeteredChild.value=
      (let state:=match (lookupKey k rows).result with
        | none=>A.core.start | some s=>PMF.pure s
       match (lookupKey k d.forwarded).result with
        | none=>state | some z=>state.bind (fun s=>A.core.step s (inputWithUnits x z))) := by
  cases old:(lookupKey k rows).result <;> cases go:(lookupKey k d.forwarded).result <;>
    simp [meteredKey,old,go,child_then_law,PMF.pure_map,initial,step]

def chargeDirectory {n b : ℕ} (A : Labeled n) (x : Record n) (rows : List (Key b×A.core.State))
    (d : BankUpdate b) (once : d.keys.Nodup) (resident : A.core.State→ℕ)
    (start : PMF (MeteredChild A.core.State)) (advance : A.core.State→Record n→PMF (MeteredChild A.core.State)) :=
  let family:=meteredOn d.keys once (fun k=>meteredKey A x rows d k.val resident start advance)
  family.map (fun r=>
    (⟨(⟨⟨d.maximum,d.keys.toFinset⟩,r.value⟩ : State (Key b) A.core.State),
      r.stored,r.work,r.peak⟩ : MeteredChild (State (Key b) A.core.State)))

theorem charged_directory {n b : ℕ} (hb : 1<b) (A : Labeled n) (x : Record n)
    (s : State (Key b) A.core.State) (old : List (Key b)) (un : old.Nodup)
    (keys : old.toFinset=s.layout.keys) (positive : 0≤s.layout.maximum)
    (resident : A.core.State→ℕ) (start : PMF (MeteredChild A.core.State))
    (advance : A.core.State→Record n→PMF (MeteredChild A.core.State))
    (initial : start.map MeteredChild.value=A.core.start)
    (step : ∀s e,(advance s e).map MeteredChild.value=A.core.step s e) :
    let rows:=materialize s old (fun k hk=>keys ▸ List.mem_toFinset.mpr hk)
    let d:=(serialUpdate b old s.layout.maximum x).result
    let once:= (update_spec hb old un s.layout.maximum positive x).2.2.1
    (chargeDirectory A x rows d once resident start advance).map MeteredChild.value=
      (machine b hb A).step s x := by
  intro rows d once
  rw [←searched_update hb A s old un keys positive x]
  let law:=fun k : d.keys.toFinset=>meteredKey A x rows d k.val resident start advance
  let family:=meteredOn d.keys once law
  let mk:=fun v=> (⟨⟨d.maximum,d.keys.toFinset⟩,v⟩ : State (Key b) A.core.State)
  change (family.map (fun r=> (⟨mk r.value,r.stored,r.work,r.peak⟩ : MeteredChild _))).map MeteredChild.value=_
  rw [PMF.map_comp]
  change family.map (mk ∘ MeteredChild.value)=_
  rw [←PMF.map_comp,metered_on_law]
  simp only [law,metered_key_law A x rows d _ resident start advance initial step]
  rfl

end MatchingPTAS.WeightBlocks
