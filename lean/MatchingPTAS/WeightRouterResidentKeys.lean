import MatchingPTAS.WeightRouterResidentPlan
import MatchingPTAS.WeightRoutedArrival
import MatchingPTAS.WeightRouterEOFExecution

/-! Residents of live weight blocks. A new rounded label has exactly the
original endpoints even when its weight is replaced. -/
namespace MatchingPTAS.WeightBlocks
open UnknownLength Finset WeightSparseBank Resources
variable {n b:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def residentKeys (r:ResidentPlan D) (s:State (Key b) A.core.State) : Finset (Edge n) :=
  Finset.univ.biUnion fun i:s.layout.keys=>(r.ids (s.values i)).toFinset

theorem resident_keys_iff (r:ResidentPlan D) (s:State (Key b) A.core.State) (e:Edge n) :
    e∈residentKeys r s ↔ ∃i:s.layout.keys,e∈r.ids (s.values i):=by simp [residentKeys]

theorem resident_keys_empty (r:ResidentPlan D):residentKeys (b:=b) r WeightSparseBank.start=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e seen
  obtain ⟨i,_⟩:=(resident_keys_iff ..).mp seen
  exact Finset.notMem_empty _ i.property

theorem resident_keys_step (r:ResidentPlan D) (s:State (Key b) A.core.State) (x:Record n)
    (z) (hz:z∈(advance (rules n b) A.core.start (step A) s x).support) :
    residentKeys r z⊆insert x.edge (residentKeys r s) := by
  obtain ⟨vec,hvec,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
  let law:=fun i:(update (rules n b) s.layout x).keys=>
    if i.val∈hits b x then (locate A.core.start s.layout.keys s.values i.val).bind (fun a=>step A i.val a x)
    else locate A.core.start s.layout.keys s.values i.val
  have lawVec:vec∈(drawOn _ law).support:=hvec
  intro e seen
  obtain ⟨i,hi⟩:=(resident_keys_iff ..).mp seen
  have one:vec i∈(law i).support:=by
    have marginal:(drawOn _ law).map (fun u=>u i)=law i:=(drawOn_coord _ law i PMF.pure).trans (PMF.bind_pure _)
    rw [←marginal]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨vec,lawVec,rfl⟩
  have prev (y) (possible:y∈(locate A.core.start s.layout.keys s.values i.val).support)
      (a)(kept:a∈r.ids y) : a∈residentKeys r s:=by
    by_cases exist:i.val∈s.layout.keys
    · rw [locate,dif_pos exist] at possible
      have eq:=(PMF.mem_support_pure_iff _ _).mp possible
      exact (resident_keys_iff ..).mpr ⟨⟨i.val,exist⟩,eq ▸ kept⟩
    · rw [locate,dif_neg exist] at possible
      rw [r.start y possible] at kept
      simp at kept
  by_cases hit:i.val∈hits b x
  · rw [show law i=_ from if_pos hit] at one
    obtain ⟨old,ho,hs⟩:=(PMF.mem_support_bind_iff _ _ _).mp one
    rcases r.step old (reweight b i.val.1 i.val.2 x) (vec i) hs e hi with new|kept
    · exact Finset.mem_insert.mpr (Or.inl new)
    · exact Finset.mem_insert_of_mem (prev _ ho _ kept)
  · rw [show law i=_ from if_neg hit] at one
    exact Finset.mem_insert_of_mem (prev _ one _ hi)

theorem retained_packet_keys (r:ResidentPlan D) (s:State (Key b) A.core.State) (k:Key b) {x:Record n}
    (seen:x∈lookup (storedPacket D s) k) : x.edge∈residentKeys r s := by
  change x∈(if h:k∈s.layout.keys then (D.rows (s.values ⟨k,h⟩)).toFinset else ∅) at seen
  by_cases hk:k∈s.layout.keys
  · rw [dif_pos hk] at seen
    exact (resident_keys_iff ..).mpr ⟨⟨k,hk⟩,r.selected _ x (List.mem_toFinset.mp seen)⟩
  · rw [dif_neg hk] at seen;exact (Finset.notMem_empty _ seen).elim

theorem candidate_keys (r:ResidentPlan D) (s:State (Key b) A.core.State) (M:Finset (Edge n))
    (member:M∈∅::choices s.layout.keys (lookup (storedPacket D s))) : M⊆residentKeys r s := by
  rcases List.mem_cons.mp member with empty|candidate
  · subst M;exact empty_subset _
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp candidate
  intro e he
  have stored:=WeightMerge.greedy_sub WeightModel.ends (edgeList s.layout.keys (lookup (storedPacket D s)) i) he
  obtain ⟨z,hz,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp stored)
  obtain ⟨k,_,_,x,hx,tag⟩:=(tag_mem _ _ _ _).mp hz
  exact (congrArg Prod.fst tag).trans eq ▸ retained_packet_keys r s k hx

def residentOrder (r:ResidentPlan D) (s:State (Key b) A.core.State) (ks:List (Key b)) (eq:ks.toFinset=s.layout.keys) :=
  ks.attach.flatMap fun k=>r.ids (s.values ⟨k.val,eq ▸ List.mem_toFinset.mpr k.property⟩)

theorem resident_order (r:ResidentPlan D) (s:State (Key b) A.core.State) (ks:List (Key b)) (eq:ks.toFinset=s.layout.keys) :
    (residentOrder r s ks eq).toFinset=residentKeys r s := by
  ext e
  rw [resident_keys_iff,List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨k,_,hit⟩:=List.mem_flatMap.mp h
    exact ⟨⟨k.val,eq ▸ List.mem_toFinset.mpr k.property⟩,hit⟩
  · rintro ⟨i,hit⟩
    have key:i.val∈ks:=List.mem_toFinset.mp (eq.symm ▸ i.property)
    exact List.mem_flatMap.mpr ⟨⟨i.val,key⟩,List.mem_attach ..,hit⟩

theorem reached_resident_order (r:ResidentPlan D) (xs:List (Record n)) (s:State (Key b) A.core.State)
    (ks:List (Key b)) (eq:ks.toFinset=s.layout.keys) (live:s∈(run (rules n b) A.core.start (step A) xs).support) :
    (residentOrder r s ks eq).length≤ks.length*r.limit := by
  have per (k:{j // j∈ks}) :
      let j:s.layout.keys:=⟨k.val,eq ▸ List.mem_toFinset.mpr k.property⟩
      (r.ids (s.values j)).length≤r.limit:=by
    intro j
    have found:(lookupKey j.val (materialize s ks (fun k h=>eq ▸ List.mem_toFinset.mpr h))).result=some (s.values j):=by
      rw [lookupKey_eq,materialize_lookup s ks eq j.val,dif_pos j.prop]
    exact r.size _ _ (stored_key_input A xs s live ks eq j.val (s.values j) found)
  have len:=List.sum_le_card_nsmul (ks.attach.map (fun k=>(r.ids (s.values ⟨k.val,eq ▸ List.mem_toFinset.mpr k.property⟩)).length)) r.limit
    (by intro x h;obtain ⟨j,_,rfl⟩:=List.mem_map.mp h;exact per j)
  simpa only [residentOrder,List.length_flatMap,List.length_map,List.length_attach,smul_eq_mul,Function.comp_def] using len

theorem reached_residents (r:ResidentPlan D) (xs:List (Record n)) (s:State (Key b) A.core.State)
    (live:s∈(run (rules n b) A.core.start (step A) xs).support) :
    (residentKeys r s).card≤s.layout.keys.card*r.limit := by
  have each (j:s.layout.keys):((r.ids (s.values j)).toFinset).card≤r.limit:=by
    let ls:=s.layout.keys.toList
    have eq:ls.toFinset=s.layout.keys:=Finset.toList_toFinset ..
    have found:(lookupKey j.val (materialize s ls (fun k h=>eq ▸ List.mem_toFinset.mpr h))).result=some (s.values j):=by
      rw [lookupKey_eq,materialize_lookup s ls eq j.val,dif_pos j.prop]
    have src:=stored_key_input A xs s live ls eq j.val (s.values j) found
    exact (List.toFinset_card_le _).trans (r.size _ _ src)
  let cap:=r.limit
  apply (Finset.card_biUnion_le).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)

end MatchingPTAS.WeightBlocks
