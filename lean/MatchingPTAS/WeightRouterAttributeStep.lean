import MatchingPTAS.WeightRouterOriginalMap
import MatchingPTAS.WeightRouterResidentKeys

/-! Price a single attribute-table update from the existing weights and
physical next-state directory. The only extra copies contain original
edge identifiers and their positive rational numerators and denominators. -/
namespace MatchingPTAS.WeightBlocks
open UnknownLength Finset WeightSparseBank Resources Resources.Serial
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def attributeWork (v s:ℕ) :=s*(6*v+1)+(s+1)*s*(6*v)
def attributeSpace (v B s:ℕ) :=3*((v+v+(B+B)+1)*(s+1))+(v+v+1)*s+(6*v+1)*(s+1)+(s+1)+8*(v+B+1)

def LabelArray (n B s:ℕ) :={xs:List (SmallRecord n B)//xs.length≤s+1}
def AddressArray (n s:ℕ) :={xs:List (Edge n)//xs.length≤s}

theorem attribute_registers (ids:n≤2^v) (B m:ℕ) :
    Nonempty ((Vector (LabelArray n B m) 3 × AddressArray n m) ↪ Fin (2^(attributeSpace v B m))) ∧
    (∀ (newRows:List (Edge n)) (_:newRows.length≤m) (e:Edge n),
      (Resources.Serial.ProbeWires.seekKey (Resources.Serial.ProbeWires.edgeKey ids e) (Resources.Serial.ProbeWires.edgeKey ids) newRows).length≤(6*v+1)*(m+1)) := by
  let a:=((selectionCodec ids B (m+1)).vec 3).pair (edgeRowsCodec ids m)
  have fits:((v+v+(B+B)+1)*(m+1))*3+(v+v+1)*m≤attributeSpace v B m:=by dsimp [attributeSpace];ring_nf;omega
  constructor
  · exact ⟨(⟨a.put,a.inj⟩: (Vector (LabelArray n B m) 3 × AddressArray n m) ↪ _).trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) fits))⟩
  · intro ys sz e
    have eq:=Resources.Serial.ProbeWires.seekKey_len (Resources.Serial.ProbeWires.edgeKey ids e) (Resources.Serial.ProbeWires.edgeKey ids) ys 0
    rw [Nat.zero_add] at eq
    rw [eq]
    apply (find_spec _ _ _ 0).2.trans
    change 0+ys.length*(3*(v+v))≤_;rw [Nat.zero_add]
    have bound:=Nat.mul_le_mul_right (3*(v+v)) sz
    nlinarith only [bound]

theorem attribute_step (r:ResidentPlan D) (hb:1<b) (hn:0<n) (ids:n≤2^v) (G:GraphInput n)
    (B:ℕ) (data:∀x∈G.records,recordBound B x)
    (xs:List (Record n)) (s:State (Key b) A.core.State) (hs:s∈(run (rules n b) A.core.start (step A) xs).support)
    (next:Record n) (physical:next∈G.records) (z) (hz:z∈(advance (rules n b) A.core.start (step A) s next).support)
    (ks:List (Key b)) (eq:ks.toFinset=z.layout.keys) (once:ks.Nodup)
    (old:List (Record n)) (source:∀x∈old,x∈G.records) (oldKeys:rowKeys old=residentKeys r s) (unique:(old.map Record.edge).Nodup) :
    let newList:=residentOrder r z ks eq
    let M:=b*(b+Nat.log b n+1)*r.limit
    let y:=carryRows ids newList old next
    rowKeys y.result=residentKeys r z ∧ (∀x∈y.result,x∈G.records) ∧
    y.result.length≤M ∧ newList.length≤M ∧ old.length≤M ∧ y.gates≤attributeWork v M ∧
    (∀ls∈[old,next::old.filter (fun x=>decide (x.edge≠next.edge)),y.result],
      ∃packed:{rs:List (SmallRecord n B)//rs.length≤M+1},packed.val.map Subtype.val=ls) := by
  intro newList M y
  have live:z∈(run (rules n b) A.core.start (step A) (xs++[next])).support:=by
    rw [run_append];exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨s,hs,hz⟩
  have shapeS:=shape_law (rules n b) A.core.start (step A) xs s hs
  have shapeZ:=shape_law (rules n b) A.core.start (step A) (xs++[next]) z live
  have nS:s.layout.keys.card≤b*(b+Nat.log b n+1):=by rw [shapeS];exact prefix_count hn hb xs
  have nZ:z.layout.keys.card≤b*(b+Nat.log b n+1):=by rw [shapeZ];exact prefix_count hn hb (xs++[next])
  have oldSize:old.length≤M:=by
    have bound:=(reached_residents r xs s hs).trans (Nat.mul_le_mul_right _ nS)
    rw [←oldKeys,rowKeys,List.toFinset_card_of_nodup unique,List.length_map] at bound
    exact bound
  have num:ks.length=z.layout.keys.card:=by rw [←eq,List.toFinset_card_of_nodup once]
  have regular:newList.length≤M:=(reached_resident_order r _ z ks eq live).trans (Nat.mul_le_mul_right _ (num.le.trans nZ))
  have kept:=resident_keys_step r s next z hz
  have table:newList.toFinset=residentKeys r z:=resident_order ..
  obtain ⟨correct,gates⟩:=carry_rows ids newList old next
  change y.result=_ at correct
  rw [table] at correct
  have targets:rowKeys y.result=residentKeys r z:=by
    rw [correct,carry_original_keys,oldKeys,Finset.inter_eq_left.mpr kept]
  have valid:=carry_original_sound (fun x=>x∈G.records) (residentKeys r z) old next source physical
  have count:=(carry_original_rows (residentKeys r z) old next unique).2.trans
    ((reached_residents r _ z live).trans (Nat.mul_le_mul_right _ nZ))
  refine ⟨targets,by rw [correct];exact valid,by rw [correct];exact count,regular,oldSize,gates.trans ?_,?_⟩
  · dsimp [attributeWork];gcongr
  · intro ls mem
    rw [correct] at mem
    obtain ⟨packed,decoded⟩:=original_map_buffers ids B old next (residentKeys r z)
      (fun x hx=>data _ (source x hx)) (data _ physical) ls mem
    exact ⟨⟨packed.val,packed.property.trans (Nat.succ_le_succ oldSize)⟩,decoded⟩

end MatchingPTAS.WeightBlocks
