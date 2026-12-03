import MatchingPTAS.WeightRouterScan

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset
variable {n b : ℕ}

private theorem choose_exact {A : Type} (p : A→WithGates Bool) (xs : List A) :
    (gateFilter p xs).result=xs.filter (fun a=>(p a).result) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [gateFilter,List.filter_cons,ih]

private theorem has_key (k : Key b) (xs : List (Key b)) : (present k xs).result=true ↔ k∈xs := by
  induction xs with
  | nil=>simp [present]
  | cons l ls ih=>
    change ((compareKey k l).result || (present k ls).result)=true ↔ _
    rw [Bool.or_eq_true,(compare_key ..).1,ih,List.mem_cons]

theorem make_hit_unique (b : ℕ) (hb:1<b) (x : Record n) : (makeHitKeys b x).result.Nodup := by
  let f:=fun i=>offsetKey b (rowBits x) i (classCount b x).result
  have run:=gather_keys f (List.finRange b) _ (fun i=>(offset_key b x hb i).2.le)
  change (gatherKeys f (List.finRange b)).result.Nodup
  rw [run.1]
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro i j k hi hj
  have left i (k : Key b) (mem:k∈(f i).result): k.1=i:=by
    change (f i).result=some k at mem
    rw [show (f i).result=_ from (offset_key b x hb i).1] at mem
    split at mem
    · exact congrArg Prod.fst (Option.some.inj mem.symm)
    · contradiction
  exact (left i k hi).symm.trans (left j k hj)

set_option maxHeartbeats 950000 in
theorem update_spec (hb : 1<b) (old : List (Key b)) (unique : old.Nodup) (m : ℚ) (positive:0≤m) (x : Record n) :
    let a:=serialUpdate b old m x
    let u:=update (rules n b) ⟨m,old.toFinset⟩ x
    a.result.maximum=u.maximum ∧ a.result.keys.toFinset=u.keys ∧ a.result.keys.Nodup ∧
    (∀k z,(k,z)∈a.result.forwarded ↔ k∈u.keys ∧ k∈hits b x ∧ z=units b k.1 k.2 x.weight) ∧
    a.result.forwarded.length≤b := by
  intro a u
  let q:=(serialMaximum m x).result
  let hs:=(makeHitKeys b x).result
  let en:=serialEnabled n b q
  let archive:=(gateFilter en old).result
  let sent:=(gateFilter en hs).result
  let born:=(gateFilter (missing old) sent).result
  have mq : q=max m x.weight:=(serial_maximum m x positive).1
  have pos : 0≤q:=mq ▸ (positive.trans (le_max_left ..))
  have hkeys:=make_hit_keys b hb x
  have enable (k:Key b) : (en k).result=(rules n b).enabled (max m x.weight) k:=by
    change (serialEnabled n b q k).result=_
    rw [(serial_enabled n b (by omega) q pos k).1,mq]
  have hmem (k : Key b) : k∈hs ↔ k∈hits b x:=by rw [←hkeys.1];exact List.mem_toFinset.symm
  have keep (k) : k∈archive ↔ k∈old ∧ (rules n b).enabled (max m x.weight) k=true:=by
    simp [archive,choose_exact,enable]
  have send (k) : k∈sent ↔ k∈hits b x ∧ (rules n b).enabled (max m x.weight) k=true:=by
    simp [sent,choose_exact,hmem,enable]
  have newKey (k) : k∈born ↔ k∈sent ∧ k∉old:=by simp [born,choose_exact,missing,←Bool.not_eq_true,has_key]
  have saved (k) : k∈u.keys ↔ (k∈old ∨ k∈hits b x) ∧ (rules n b).enabled (max m x.weight) k=true:=by
    change k∈(old.toFinset∪hits b x).filter _ ↔ _
    simp only [mem_filter,mem_union,List.mem_toFinset];rfl
  have ab : archive.Nodup:=by rw [show archive=old.filter _ from choose_exact ..];exact unique.filter _
  have raw : hs.Nodup:=make_hit_unique b hb x
  have ss : sent.Nodup:=by rw [show sent=hs.filter _ from choose_exact ..];exact raw.filter _
  have bb : born.Nodup:=by rw [show born=sent.filter _ from choose_exact ..];exact ss.filter _
  have data : (readUnits x sent).result=sent.map (fun k=>(k,units b k.1 k.2 x.weight)):=by
    induction sent with
    | nil=>rfl
    | cons k ks ih=>simp only [readUnits,List.map_cons,ih,(serial_units k x (by omega)).1]
  refine ⟨mq,?_,?_,?_,?_⟩
  · ext k
    change k∈(archive++born).toFinset ↔ _
    rw [List.mem_toFinset,List.mem_append,keep,newKey,send,saved]
    exact (show ∀a b c:Prop,(a ∧ c ∨ (b ∧ c) ∧ ¬a) ↔ (a ∨ b) ∧ c from by intros;tauto) _ _ _
  · change (archive++born).Nodup
    exact List.nodup_append.mpr ⟨ab,bb,fun k hk l hl eq=>(newKey l|>.mp hl).2 (eq ▸ ((keep k).mp hk).1)⟩
  · intro k z
    change (k,z)∈(readUnits x sent).result ↔ _
    rw [data,List.mem_map,saved]
    constructor
    · rintro ⟨v,h,pair⟩
      obtain ⟨same,price⟩:=Prod.mk.inj pair
      subst k;subst z
      have info:=(send v).mp h
      exact ⟨⟨Or.inr info.1,info.2⟩,info.1,rfl⟩
    · rintro ⟨⟨_,enabled⟩,hit,rfl⟩;exact ⟨k,(send k).mpr ⟨hit,enabled⟩,rfl⟩
  · change (readUnits x sent).result.length≤b
    rw [data,List.length_map,show sent=hs.filter _ from choose_exact ..]
    exact (List.length_filter_le ..).trans hkeys.2.1

end MatchingPTAS.WeightBlocks
