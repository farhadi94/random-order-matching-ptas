import MatchingPTAS.WeightRouterBudget
import MatchingPTAS.WeightBlockMachine

/-! The numerical router drives the actual bounded-weight copies. On a
reachable layout its physical update has the same law as the weight-bank
transition, for arbitrary child transition and initialization laws. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset UnknownLength
variable {n b : ℕ}

def inputWithUnits (x : Record n) (z : ℕ) : Record n :=
  ⟨x.edge,(max 1 z:ℕ),by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 z)⟩

def operateBank (A : Labeled n) (x : Record n) (h : State (Key b) A.core.State) (d : BankUpdate b) :
    PMF (State (Key b) A.core.State) :=
  let ks:=d.keys.toFinset
  (drawOn ks (fun k=>
    let state:=locate A.core.start h.layout.keys h.values k.val
    match d.forwarded.lookup k.val with
    | none=>state
    | some z=>state.bind (fun s=>A.core.step s (inputWithUnits x z)))).map
      (fun y=>⟨⟨d.maximum,ks⟩,y⟩)

theorem forwarded_lookup {O : Type} [BEq O] [LawfulBEq O] (values : List (O×ℕ)) (key : O) (z : ℕ) (keep : Prop)
    (members:∀x,(key,x)∈values ↔ keep ∧ x=z) [Decidable keep] :
    values.lookup key=if keep then some z else none := by
  have done (x : ℕ) (v : List (O×ℕ)) (p:(key,x)∈v) (nz:v.lookup key=none) : False:=by
    have neq:=(List.lookup_eq_none_iff.mp nz) (key,x) p;simp at neq
  cases eq:values.lookup key with
  | none=>
    by_cases ok:keep
    · exact (done z values ((members z).mpr ⟨ok,rfl⟩) eq).elim
    · simp [ok]
  | some y=>
    obtain ⟨p,q,split,off⟩:=List.lookup_eq_some_iff.mp eq
    have mem : (key,y)∈values:=split ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨kept,val⟩:=(members y).mp mem
    simp [kept,val]

theorem operational_update (hb : 1<b) (A : Labeled n) (s : State (Key b) A.core.State) (x : Record n)
    (old : List (Key b)) (un : old.Nodup) (order : old.toFinset=s.layout.keys) (nonneg : 0≤s.layout.maximum) :
    operateBank A x s (serialUpdate b old s.layout.maximum x).result=
      (machine b hb A).step s x := by
  let d:=(serialUpdate b old s.layout.maximum x).result
  let u:=update (rules n b) s.layout x
  have current : (⟨s.layout.maximum,old.toFinset⟩ : Layout (Key b))=s.layout:=by rw [order]
  have facts:=update_spec hb old un s.layout.maximum nonneg x
  rw [current] at facts
  have layout : (⟨d.maximum,d.keys.toFinset⟩ : Layout (Key b))=u:=by
    cases e:u with | mk m ks=>
      have left : d.maximum=u.maximum:=facts.1
      have right : d.keys.toFinset=u.keys:=facts.2.1
      rw [e] at left right;rw [left,right]
  let child:=fun k : Key b=>
    let state:=locate A.core.start s.layout.keys s.values k
    match d.forwarded.lookup k with
    | none=>state
    | some z=>state.bind (fun old=>A.core.step old (inputWithUnits x z))
  let expected:=fun k : Key b=>
    let state:=locate A.core.start s.layout.keys s.values k
    if k∈hits b x then state.bind (fun f=>step (b:=b) A k f x) else state
  have agree (k : Key b) (existsK:k∈u.keys) : child k=expected k:=by
    have mem (v) : (k,v)∈d.forwarded ↔ k∈hits b x ∧ v=units b k.1 k.2 x.weight:=by
      have h:=facts.2.2.2.1 k v
      change (k,v)∈d.forwarded ↔ k∈u.keys ∧ k∈hits b x ∧ v=units b k.1 k.2 x.weight at h
      exact h.trans (and_iff_right existsK)
    have yes:=forwarded_lookup d.forwarded k _ _ mem
    dsimp only [child,expected]
    by_cases pass:k∈hits b x
    · simp only [yes,if_pos pass]
      have eq : inputWithUnits x (units b k.1 k.2 x.weight)=reweight b k.1 k.2 x:=by
        unfold inputWithUnits reweight;congr 2
        exact_mod_cast max_eq_right (show 1≤units b k.1 k.2 x.weight from le_max_left ..)
      rw [eq];rfl
    · simp only [yes,if_neg pass]
  let dispatch:=fun (l : Layout (Key b)) (act:Key b→PMF A.core.State)=>
    (drawOn l.keys (fun k=>act k.val)).map (fun y=>(⟨l,y⟩ : State (Key b) A.core.State))
  change dispatch ⟨d.maximum,d.keys.toFinset⟩ child=dispatch u expected
  rw [layout]
  dsimp only [dispatch]
  congr 1
  congr 1
  funext k;exact agree k.val k.property

end MatchingPTAS.WeightBlocks
