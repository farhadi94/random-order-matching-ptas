import MatchingPTAS.WeightRouterEOFJoint
import MatchingPTAS.WeightRouterEOFProbeCircuit

/-! The selected integer child runs sequentially in each live block.
This bounds the peak of its actual Boolean local-test tapes, sparse row
arrays, mask and address registers simultaneously with the report cache. -/
namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial Resources.Serial.ProbeWires UnknownLength WeightSparseBank Finset
variable {n b v:ℕ}

def childSearchBits (n v W R M:ℕ) :=
  1000*(2^(R^2)+1)*(R+1)^5*(n+M+1)*(indexBits W+v+indexBits (R^2*W)+1)

theorem public_probe_bits {n v W L R m M:ℕ} (lr:L≤R) (sz:m≤M) :
    localMemory n (indexBits W) L m v (indexBits (L^2*W))≤childSearchBits n v W R M := by
  have lg:indexBits (L^2*W) ≤ indexBits (R^2*W):=by unfold indexBits;gcongr
  apply (local_memory_bound ..).trans
  unfold childSearchBits
  gcongr <;> first | assumption | omega

def jointBits (b B n h v R M:ℕ) :=ReportArrays.rawBits n b v+ReportArrays.outerBitsLimit b B n h v+childSearchBits n v (b^b) R M

theorem reached_probe {A:Labeled n} {D:ChildArrayDecoder A} (r:ReturnSource D (b^b)) (hb:1<b)
    (ids:n≤2^v) (G:GraphInput n) (xs:List (Record n)) (actual:∀x∈xs,x∈G.records)
    (s:State (Key b) A.core.State) (live:s∈(run (rules n b) A.core.start (step A) xs).support)
    (ks:List (Key b)) (eq:ks.toFinset=s.layout.keys)
    (job:Key b×ℕ×List (Record n)) (found:job∈returnJobs r s ks eq) :
    let raws:=job.2.2
    let L:=job.2.1
    let bank:=bufferBank raws
    let W:=b^b
    let u:=indexBits (L^2*W)
    let E:=edgeSet raws.toFinset
    L≤r.radiusLimit ∧ raws.length≤r.rowsLimit ∧
    ∀(M:Finset (Edge n)) (_:M⊆E) (reg:Finset (Fin n)) (_:reg.card≤L),
      let used:=max (probe ids bank inputUnits u E M reg).length (install ids bank inputUnits u E reg).length
      used≤tapeMemory L raws.length v u ∧
      (∀j:Fin (2^(edgeArray (insideRows ids E reg).result).length),
        maskSet (edgeArray (insideRows ids E reg).result).get j⊆E) ∧
      localMemory n (indexBits W) L raws.length v u≤childSearchBits n v W r.radiusLimit r.rowsLimit := by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp found
  let i:s.layout.keys:=⟨j.val,eq ▸ List.mem_toFinset.mpr j.property⟩
  let state:=s.values i
  let raw:=r.rows state
  let L:=r.radius state
  let W:=b^b
  let u:=indexBits (L^2*W)
  let G':=input G b i.val.1 i.val.2
  have lookup:(lookupKey i.val (materialize s ks (fun k h=>eq ▸ List.mem_toFinset.mpr h))).result=some state:=by
    rw [lookupKey_eq,materialize_lookup s ks eq i.val,dif_pos i.property]
  have read:=stored_key_input A xs s live ks eq i.val state lookup
  have input:=key_input_source hb G i.val xs actual
  have orig (q)(hq:q∈raw):q∈G'.records:=(input.2 q (r.source _ state read q hq)).1
  have bounded:IntegerInput G' W:=by
    intro e yes
    obtain ⟨lo,hi,_⟩:=integer_bounds G hb i.val.1 i.val.2 e yes
    exact ⟨units b i.val.1 i.val.2 (G.w e),rfl,(show 1≤b by omega).trans lo,hi.le⟩
  have w:∀e,retainedWeight (bufferBank raw) inputUnits e≤W:=known_units_bound G' W bounded _
    (fun y sy=>orig y (buffer_rows raw ▸ sy))
  have lim:=r.limits _ state read
  refine ⟨lim.2,lim.1,?_⟩
  intro M prior region small
  let E:=edgeSet raw.toFinset
  have count:E.card≤raw.length:=card_image_le.trans (List.toFinset_card_le _)
  have p:=flat_probe_storage ids (bufferBank raw) inputUnits u W L (indexBits W) E M region small count prior w
    (Nat.lt_pow_succ_log_self (b:=2) (by decide) _)
  exact ⟨p.1,p.2.2.1,public_probe_bits lim.2 lim.1⟩

end MatchingPTAS.WeightBlocks
