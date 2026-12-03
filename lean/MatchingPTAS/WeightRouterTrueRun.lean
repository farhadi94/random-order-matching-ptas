import MatchingPTAS.WeightRouterTrueScore
import MatchingPTAS.WeightRouterResidentKeys
import MatchingPTAS.WeightOriginalStream

/-! Physical true-label comparison and the space of its label table
on every supported run of the augmented algorithm. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources Resources.Serial WeightSparseBank Finset
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

def trueComparisonWork (b n B v m:ℕ) :=
  let w:=B+1
  let s:=1+n*(w+1)
  m*(10*(B+2))+(b+1)*(2*(n*(m*(6*v+1+0+(20*w+6)*(w+w)+1+8*w)+(15*w+5)*s))+(20*s+6)*(s+s))

theorem true_run (r:ResidentPlan D) (h:1<b) (G:GraphInput n) (hn:0<n)
    (valid:AlwaysMatching A) (ids:n≤2^v) (B:ℕ) (bounded:∀x∈G.records,recordBound B x)
    (q:List (Record n)) (order:q∈G.uniformOrder.support) :
    let Y:=machine b h A
    let Z:=keepOriginal Y (residentKeys r) (storedPacket D)
    let bound:=b*(b+Nat.log b n+1)*r.limit
    ∀z∈(Z.read Z.start q).support,
      let a:=storedArrays D z.1 (routeInput b q).keys
      let s:=a.trueResult ids z.2
      let U:=1+n*(B+2)
      (s.result.getD []).toFinset=originalWinner G.w (storedPacket D z.1) ∧
      s.gates≤trueComparisonWork b n B v bound ∧
      z.2.length≤bound ∧
      (∀p q:Fraction,p.width≤U→q.width≤U→(measuredCompare p q).peak≤16*U+3) := by
  intro Y Z bound z Hz a s U
  have inG (x)(hx:x∈q):x∈G.records:=mem_toList.mp (((G.uniformOrder_support q).mp order).mem_iff.mp hx)
  have empty (s) (hs:s∈Y.start.support):residentKeys (b:=b) r s=∅:=by
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hs;exact resident_keys_empty r
  obtain ⟨keys,sound,unique,size⟩:=keep_original_invariant Y (residentKeys r) (storedPacket D) empty
    (resident_keys_step r) (fun x=>x∈G.records) q inG z Hz
  have prop:=keep_original_projects Y (residentKeys r) (storedPacket D) q
  have actual:z.1∈(run (rules n b) A.core.start (step A) q).support:=by
    change z.1∈(Y.read Y.start q).support
    rw [←prop];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,Hz,rfl⟩
  have packet:storedPacket D z.1∈(packets G b A).support:=by
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨q,order,(PMF.mem_support_bind_iff _ _ _).mpr ⟨z.1,actual,?_⟩⟩
    rw [report_of_rows D z.1];simp
  have has (M)(hm:M∈choices (storedPacket D z.1).keys (lookup (storedPacket D z.1))):M⊆rowKeys z.2:=
    by rw [keys];exact candidate_keys r z.1 M (List.mem_cons_of_mem _ hm)
  have fits (x)(hx:x∈z.2):recordBound B x:=bounded x (sound x hx)
  have one:=a.true_result ids G A valid packet z.2 B fits sound has
  have layout:=shape_law (rules n b) A.core.start (step A) q z.1 actual
  have count:z.1.layout.keys.card≤b*(b+Nat.log b n+1):=by rw [layout];exact prefix_count hn h q
  have cap:z.2.length≤bound:=size.trans ((reached_residents r q z.1 actual).trans (Nat.mul_le_mul_right _ count))
  have word:val (savedPrecision z.2).result.word≤B+1:=(saved_precision z.2 B fits).2.2.1
  refine ⟨one.1,one.2.trans ?_,cap,?_⟩
  · dsimp [trueComparisonWork]
    gcongr
  · intro a b ha hb;apply (measured_compare a b).2.trans;nlinarith only [ha,hb]

end MatchingPTAS.WeightBlocks
