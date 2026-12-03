import MatchingPTAS.WeightRouterTotal

/-! Sequential key and receipt searches also drive the child transitions
themselves. A previously held child is reused by reference. A lookup
miss invokes the bounded-range initializer. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources.Serial WeightSparseBank Finset UnknownLength
variable {n b : ℕ}

theorem lookupKey_eq {σ : Type} (k : Key b) (rows : List (Key b×σ)) :
    (lookupKey k rows).result=rows.lookup k := by
  induction rows with
  | nil=>rfl
  | cons p tail ih=>
    obtain ⟨l,v⟩:=p
    have cmp : (compareKey k l).result=(k==l):=Bool.eq_iff_iff.mpr ((compare_key k l).1.trans beq_iff_eq.symm)
    simp only [lookupKey,List.lookup_cons,cmp]
    cases (k==l) <;> simp [ih]

def materialize {σ : Type} (s : State (Key b) σ) (old : List (Key b))
    (held:∀k∈old,k∈s.layout.keys) : List (Key b×σ) :=
  old.attach.map (fun idx=>(idx.val,s.values ⟨idx.val,held idx.val idx.property⟩))

theorem materialize_keys {σ : Type} (s : State (Key b) σ) (old : List (Key b))
    (held:∀k∈old,k∈s.layout.keys) : (materialize s old held).map Prod.fst=old := by
  simpa only [materialize,List.map_map,Function.comp_def] using List.attach_map_subtype_val old

theorem materialize_lookup {σ : Type} (s : State (Key b) σ) (old : List (Key b))
    (keys:old.toFinset=s.layout.keys) (k : Key b) :
    let st:=materialize s old (fun _ hl=>keys ▸ List.mem_toFinset.mpr hl)
    st.lookup k=if hk:k∈s.layout.keys then some (s.values ⟨k,hk⟩) else none := by
  intro st
  have ids:st.map Prod.fst=old:=materialize_keys ..
  by_cases hk:k∈s.layout.keys
  · rw [dif_pos hk]
    cases eq:st.lookup k with
    | none=>
      have key : k∈old:=List.mem_toFinset.mp (keys ▸ hk)
      have z : k∈st.map Prod.fst:=ids ▸ key
      obtain ⟨⟨l,y⟩,member,he⟩:=List.mem_map.mp z
      cases he
      have different:=(List.lookup_eq_none_iff.mp eq) (l,y) member
      simp at different
    | some a=>
      obtain ⟨before,after,split,_⟩:=List.lookup_eq_some_iff.mp eq
      have occurs:(k,a)∈st:=split ▸ List.mem_append_right _ List.mem_cons_self
      obtain ⟨idx,_,same⟩:=List.mem_map.mp occurs
      obtain ⟨l,hl⟩:=idx
      have x:l=k:=congrArg Prod.fst same
      cases x
      exact congrArg some (congrArg Prod.snd same).symm
  · rw [dif_neg hk]
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have occ:p.1∈old:= ids ▸ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have ne:p.1≠k:=fun e=>hk (e ▸ (keys ▸ List.mem_toFinset.mpr occ))
    simpa using ne.symm

def searchedBank (A : Labeled n) (x : Record n) (rows : List (Key b×A.core.State)) (d : BankUpdate b) :=
  (drawOn d.keys.toFinset (fun i=>
    let state:=match (lookupKey i.val rows).result with
      | none=>A.core.start
      | some s=>PMF.pure s
    match (lookupKey i.val d.forwarded).result with
    | none=>state
    | some z=>state.bind (fun s=>A.core.step s (inputWithUnits x z)))).map
      (fun z=>(⟨⟨d.maximum,d.keys.toFinset⟩,z⟩ : State (Key b) A.core.State))

theorem searched_update (hb:1<b) (A : Labeled n) (s : State (Key b) A.core.State)
    (old : List (Key b)) (un:old.Nodup) (keys:old.toFinset=s.layout.keys) (hi:0≤s.layout.maximum) (x:Record n) :
    let rows:=materialize s old (fun k hk=>keys ▸ List.mem_toFinset.mpr hk)
    searchedBank A x rows (serialUpdate b old s.layout.maximum x).result = (machine b hb A).step s x := by
  intro rows
  rw [←operational_update hb A s x old un keys hi]
  unfold searchedBank operateBank
  congr 2
  funext k
  rw [lookupKey_eq,lookupKey_eq,show rows.lookup k.val=_ from materialize_lookup s old keys k.val]
  unfold locate
  by_cases inOld:k.val∈s.layout.keys
  · rw [dif_pos inOld,dif_pos inOld] <;> rfl
  · rw [dif_neg inOld,dif_neg inOld] <;> rfl

end MatchingPTAS.WeightBlocks
