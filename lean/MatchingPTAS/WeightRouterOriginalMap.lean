import MatchingPTAS.WeightRetainedLabels
import MatchingPTAS.WeightRouterEOFProbeCircuit
import MatchingPTAS.WeightRouterEOFRecovery

/-! Original rational attributes follow the retained edge identifiers. The
update scans the sparse next-state occurrences directly; repetitions need
no hash table or dense adjacency matrix. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial Resources.Serial.ProbeWires Finset
variable {n v:ℕ}

def differsFrom (ids:n≤2^v) (e:Edge n) (y:Record n) : WithGates Bool :=
  let same:=equal (edgeKey ids e) (edgeKey ids y.edge)
  let out:=gNot same.result
  ⟨out.result,same.gates+out.gates⟩

def keepAddress (ids:n≤2^v) (newRows:List (Edge n)) (y:Record n) : WithGates Bool :=
  let r:=find (edgeKey ids y.edge) (edgeKey ids) newRows 0
  ⟨r.result.isSome,r.gates⟩

def carryRows (ids:n≤2^v) (newRows:List (Edge n)) (old:List (Record n)) (x:Record n) :=
  let previous:=gateFilter (differsFrom ids x.edge) old
  let kept:=gateFilter (keepAddress ids newRows) (x::previous.result)
  (⟨kept.result,previous.gates+kept.gates⟩:WithGates (List (Record n)))

private theorem key_test (ids:n≤2^v) (e f:Edge n) : val (edgeKey ids e)=val (edgeKey ids f) ↔ e=f:=by
  have cast (a:Edge n):val (edgeKey ids a)=(edgeCode ids a).val:=fromNat_val _ _ (edgeCode ids a).isLt
  rw [cast,cast];exact ⟨fun h=>edgeCode_inj ids (Fin.ext h),fun h=>h ▸ rfl⟩

private theorem differs_from (ids:n≤2^v) (e:Edge n) (y:Record n) :
    (differsFrom ids e y).result=decide (y.edge≠e) ∧ (differsFrom ids e y).gates=6*v+1:=by
  obtain ⟨eq,c⟩:=equal_spec (edgeKey ids e) (edgeKey ids y.edge)
  have field:(equal (edgeKey ids e) (edgeKey ids y.edge)).result=decide (y.edge=e):=by
    apply Bool.eq_iff_iff.mpr;rw [eq,decide_eq_true_eq,key_test];exact eq_comm
  simp only [differsFrom,gNot,field,c];constructor <;> simp <;> omega

private theorem keep_address (ids:n≤2^v) (ls:List (Edge n)) (y:Record n) :
    (keepAddress ids ls y).result=decide (y.edge∈ls.toFinset) ∧ (keepAddress ids ls y).gates≤ls.length*(6*v):=by
  obtain ⟨eq,c⟩:=find_spec (edgeKey ids y.edge) (edgeKey ids) ls 0
  constructor
  · change (find _ _ _ _).result.isSome=_;rw [eq];apply Bool.eq_iff_iff.mpr
    simp [key_test,List.find?_isSome]
  · change (find _ _ ls 0).gates≤_
    apply c.trans;rw [Nat.zero_add];exact le_of_eq (by ring)

theorem carry_rows (ids:n≤2^v) (next:List (Edge n)) (old:List (Record n)) (x:Record n) :
    let z:=carryRows ids next old x
    z.result=carryOriginal next.toFinset old x ∧
    z.gates≤old.length*(6*v+1)+(old.length+1)*next.length*(6*v) := by
  intro z
  let diff:=differsFrom ids x.edge
  let present:=keepAddress ids next
  let f:=gateFilter diff old
  have a:=gate_filter diff old (6*v+1) (fun p _=>(differs_from ids x.edge p).2.le)
  have as:f.result=old.filter (fun y=>decide (y.edge≠x.edge)):=a.1.trans (List.filter_congr (fun y _=>(differs_from ids x.edge y).1))
  have b:=gate_filter present (x::f.result) (next.length*(6*v)) (fun p _=>(keep_address ids next p).2)
  have sz:f.result.length≤old.length:=as ▸ List.length_filter_le _ _
  constructor
  · exact b.1.trans ((List.filter_congr (fun y _=>(keep_address ids next y).1)).trans (congrArg (fun ls=>(x::ls).filter (fun y=>decide (y.edge∈next.toFinset))) as))
  · change f.gates+(gateFilter present (x::f.result)).gates≤_
    apply Nat.add_le_add a.2
    rw [Nat.mul_assoc]
    apply b.2.trans;apply Nat.mul_le_mul_right;simpa using Nat.succ_le_succ sz

theorem original_map_buffers (ids:n≤2^v) (B:ℕ) (old:List (Record n)) (x:Record n) (keep:Finset (Edge n))
    (seen:∀y∈old,recordBound B y) (one:recordBound B x) :
    let buffers:=[old,x::old.filter (fun y=>decide (y.edge≠x.edge)),carryOriginal keep old x]
    ∀ls∈buffers,∃z:{rs:List (SmallRecord n B)//rs.length≤old.length+1},z.val.map Subtype.val=ls:=by
  intro buffers ls h
  have acc:(x::old.filter (fun y=>decide (y.edge≠x.edge))).Sublist (x::old):=(List.filter_sublist (l:=old)).cons₂ x
  have chain:ls.Sublist (x::old):=by
    simp only [buffers,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact (List.Sublist.refl _).cons x
    · exact acc
    · exact List.filter_sublist.trans acc
  have valid (y)(hy:y∈ls):recordBound B y:=by
    rcases List.mem_cons.mp (chain.subset hy) with rfl|q;exact one;exact seen y q
  refine ⟨⟨narrowSource B ls valid,(List.length_map (as:=ls.attach) _).le.trans ((List.length_attach (l:=ls)).le.trans chain.length_le)⟩,?_⟩
  simpa only [narrowSource,List.map_map,Function.comp_def] using List.attach_map_subtype_val ls

end MatchingPTAS.WeightBlocks
