import MatchingPTAS.WeightRouterUpdate
import MatchingPTAS.WeightRouterRegisters

/-! Fixed-width storage for the lists materialized by an update.
Repeated keys and different traversal orders are allowed by the codec.
The precision bound is only used to count bits after the execution. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset
variable {b n : ℕ}

def listRegisters {A : Type} {bits : ℕ} (c : Codec A bits) (t : ℕ) :
    Codec {xs : List A // xs.length≤t} ((bits+1)*t) := by
  let fmt:=c.opt.vec t
  let padded:=fun xs : List A=>Vector.ofFn (fun i : Fin t=>xs[i.val]?)
  refine ⟨fun xs=>fmt.put (padded xs.val),?_⟩
  intro x y h
  have eq:=fmt.inj h
  apply Subtype.ext;apply List.ext_getElem?
  intro i
  by_cases less:i<t
  · simpa [padded] using congrArg (fun v : Vector (Option A) t=>v[i]) eq
  · rw [List.getElem?_eq_none (by have:=x.property;omega),List.getElem?_eq_none (by have:=y.property;omega)]

def slotBits (B b : ℕ) := b+(B+B+b)

def keyRows (b B t : ℕ) := {xs : List (BoundedKey b B) // xs.length≤t}

def keyRowsCodec (B t : ℕ) (hb : 1<b) : Codec (keyRows b B t) ((slotBits B b+1)*t) :=
  listRegisters (keyCodec B hb) t

def reportedRows (b B t : ℕ) := {xs : List (BoundedKey b B×Fin (b^b)) // xs.length≤t}

def reportedCodec (B t : ℕ) (hb : 1<b) : Codec (reportedRows b B t) ((slotBits B b+b^b+1)*t) := by
  let unit : Codec (Fin (b^b)) (b^b):=⟨Fin.castLE (b^b).lt_two_pow_self.le,fun _ _ h=>Fin.ext (congrArg (fun u:Fin (2^(b^b))=>u.val) h)⟩
  exact listRegisters ((keyCodec B hb).pair unit) t

private theorem input_units_bounded (b : ℕ) (hb:1<b) (x : Record n) (k : Key b) (hit:k∈hits b x) :
    units b k.1 k.2 x.weight<b^b := by
  let G : GraphInput n:=⟨{x.edge},fun _=>x.weight,fun _ _=>x.positive⟩
  have seen : x.edge∈(input G b k.1 k.2).edges:=mem_filter.mpr ⟨by simp [G],(mem_hits x k).mp hit⟩
  exact (integer_bounds G hb k.1 k.2 x.edge seen).2.1

theorem narrow_key_list (B t : ℕ) (xs : List (Key b)) (size : xs.length≤t)
    (interval : ∀k∈xs,-((B:ℤ)+b)≤exponent k ∧ exponent k≤B) :
    ∃line:keyRows b B t,line.val.map Subtype.val=xs := by
  have build (zs : List (Key b)) (ok : ∀k∈zs,-((B:ℤ)+b)≤exponent k ∧ exponent k≤B) :
      ∃ us : List (BoundedKey b B),us.map Subtype.val=zs := by
    induction zs with
    | nil => exact ⟨[],rfl⟩
    | cons k zs ih =>
      obtain ⟨us,hu⟩:=ih (fun y m=>ok y (List.mem_cons_of_mem _ m))
      exact ⟨(⟨k,ok _ List.mem_cons_self⟩ : BoundedKey b B)::us,congrArg (List.cons k) hu⟩
  obtain ⟨line,eq⟩:=build xs interval
  have len : line.length=xs.length := (List.length_map (as:=line) _).symm.trans (congrArg List.length eq)
  exact ⟨⟨line,len.le.trans size⟩,eq⟩

theorem narrow_reported_list (B t : ℕ) (xs : List (Key b×ℕ)) (size : xs.length≤t)
    (interval : ∀k z,(k,z)∈xs→(-((B:ℤ)+b)≤exponent k ∧ exponent k≤B) ∧ z<b^b) :
    ∃line:reportedRows b B t,line.val.map (fun p=>(p.1.val,p.2.val))=xs := by
  let restore : BoundedKey b B × Fin (b^b)→Key b × ℕ:=fun p=>(p.1.val,p.2.val)
  have build (zs : List (Key b × ℕ)) (ok : ∀k z,(k,z)∈zs→(-((B:ℤ)+b)≤exponent k ∧ exponent k≤B) ∧ z<b^b) :
      ∃ us : List (BoundedKey b B × Fin (b^b)),us.map restore=zs := by
    induction zs with
    | nil => exact ⟨[],rfl⟩
    | cons kz zs ih =>
      obtain ⟨k,z⟩:=kz
      obtain ⟨us,hu⟩:=ih (fun y j m=>ok y j (List.mem_cons_of_mem _ m))
      have good:=ok k z List.mem_cons_self
      exact ⟨((⟨k,good.1⟩ : BoundedKey b B),⟨z,good.2⟩)::us,congrArg (List.cons (k,z)) hu⟩
  obtain ⟨line,eq⟩:=build xs interval
  have len : line.length=xs.length := (List.length_map (as:=line) _).symm.trans (congrArg List.length eq)
  exact ⟨⟨line,len.le.trans size⟩,eq⟩

theorem update_scratch_rows (hb:1<b) (hn:0<n) (B:ℕ) (q : List (Record n)) (fit:∀y∈q,recordBound B y)
    (x : Record n) (fitX:recordBound B x) (old : List (Key b)) (un:old.Nodup) (keys:old.toFinset=(shape (rules n b) q).keys) :
    let T:=b*(b+Nat.log b n+1)
    let m:=(shape (rules n b) q).maximum
    let h:=(makeHitKeys b x).result
    let d:=(serialUpdate b old m x).result
    (∃line:keyRows b B T,line.val.map Subtype.val=old) ∧
    (∃line:keyRows b B b,line.val.map Subtype.val=h) ∧
    (∃line:keyRows b B T,line.val.map Subtype.val=d.keys) ∧
    ∃line:reportedRows b B b,line.val.map (fun p=>(p.1.val,p.2.val))=d.forwarded := by
  intro T m h d
  have oldSize:old.length≤T:=by rw [←List.toFinset_card_of_nodup un,keys];exact prefix_count hn hb q
  have oldBand (k) (inOld:k∈old) : -((B:ℤ)+b)≤exponent k ∧ exponent k≤B:=
    live_exponent_precision B hb q fit k (keys ▸ List.mem_toFinset.mpr inOld)
  have hit:=make_hit_keys b hb x
  have hitBand (k) (here:k∈h) : -((B:ℤ)+b)≤exponent k ∧ exponent k≤B:=hit_exponent hb x fitX k (hit.1 ▸ List.mem_toFinset.mpr here)
  have facts:=update_spec hb old un m (max_nonneg q) x
  let new:=shape (rules n b) (q++[x])
  have current : (⟨m,old.toFinset⟩ : Layout (Key b))=shape (rules n b) q:=by rw [keys]
  have eq : d.keys.toFinset=new.keys:=by rw [show new=update (rules n b) (shape (rules n b) q) x from shape_append ..,←current];exact facts.2.1
  have freshSize : d.keys.length≤T:=by rw [←List.toFinset_card_of_nodup facts.2.2.1,eq];exact prefix_count hn hb (q++[x])
  have all (y) (occ:y∈q++[x]):recordBound B y:=by
    rcases List.mem_append.mp occ with l|r
    · exact fit y l
    · exact List.mem_singleton.mp r ▸ fitX
  refine ⟨narrow_key_list B T old oldSize oldBand,narrow_key_list B b h hit.2.1 hitBand,
    narrow_key_list B T d.keys freshSize (fun k hk=>live_exponent_precision B hb _ all k (eq ▸ List.mem_toFinset.mpr hk)),?_⟩
  apply narrow_reported_list B b _ facts.2.2.2.2
  intro k z hz
  obtain ⟨_,belongs,rfl⟩:=(facts.2.2.2.1 k z).mp hz
  exact ⟨hit_exponent hb x fitX k belongs,input_units_bounded b hb x k belongs⟩

end MatchingPTAS.WeightBlocks
