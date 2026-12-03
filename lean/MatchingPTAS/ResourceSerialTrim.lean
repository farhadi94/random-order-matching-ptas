import MatchingPTAS.ResourceSerialCard
import MatchingPTAS.ResourceSerialFilters
import MatchingPTAS.ResourcePriceCallback

namespace MatchingPTAS.Resources.Serial

def incidence {n a} (ids : n≤2^a) (x : Fin n) (e : Edge n) : WithGates Bool :=
  let l:=vertexEq ids e.lo x;let h:=vertexEq ids e.hi x;let r:=gOr l.result h.result
  ⟨r.result,l.gates+h.gates+r.gates⟩

theorem incidence_spec {n a} (ids : n≤2^a) (x : Fin n) (e : Edge n) :
    (incidence ids x e).result=decide (e.lo=x ∨ e.hi=x) ∧ (incidence ids x e).gates=6*a+1 := by
  obtain ⟨l,lc⟩:=vertex_eq ids e.lo x;obtain ⟨h,hc⟩:=vertex_eq ids e.hi x
  simp [incidence,gOr,l,h,lc,hc];omega

def smallDegree {n a} (ids : n≤2^a) (E : Finset (Edge n)) (w d : ℕ) (x : Fin n) : WithGates Bool :=
  let touching:=markedRows (incidence ids x) (edgeArray E) [] 0
  let small:=listAtMost w d touching.result
  ⟨small.result,touching.gates+small.gates⟩

def degreeGates (a w D : ℕ) := D*(6*a+1)+D*(5*w)+(6*w+1)

theorem small_degree {n a} (ids : n≤2^a) (E : Finset (Edge n)) (w d : ℕ) (x : Fin n)
    (small : E.card<2^w) (fit : d+1<2^w) :
    (smallDegree ids E w d x).result=decide (localDegree E x≤d) ∧
    (smallDegree ids E w d x).gates≤degreeGates a w E.card := by
  let touching:=markedRows (incidence ids x) (edgeArray E) [] 0
  obtain ⟨eq,c⟩:=marked_rows (incidence ids x) (edgeArray E) [] 0 (6*a+1)
    (fun e _=>(incidence_spec ids x e).2.le)
  have list : touching.result=(edgeArray E).filter (fun e=>decide (e.lo=x ∨ e.hi=x)):=by
    simpa [touching,funext (fun e=>(incidence_spec ids x e).1)] using eq
  have len : touching.result.length=localDegree E x:=by
    rw [list,←List.toFinset_card_of_nodup (List.Nodup.filter _ (by simp [edgeArray]))]
    unfold localDegree;congr 1;ext e;simp
  have le : touching.result.length≤E.card:=by rw [list,←length_edgeArray E];exact List.length_filter_le ..
  obtain ⟨l,g⟩:=list_at_most w d touching.result (le.trans_lt small) fit
  rw [len] at l
  constructor
  · exact l
  · change touching.gates+(listAtMost w d touching.result).gates≤_
    have sz : touching.gates≤ E.card*(6*a+1):=by simpa only [Nat.zero_add,length_edgeArray] using c
    unfold degreeGates;rw [g];have dc:=Nat.mul_le_mul_right (5*w) le;omega

def trimBits {n a} (ids : n≤2^a) (E : Finset (Edge n)) (w d : ℕ) :=
  let test:=fun e : Edge n=>let l:=smallDegree ids E w d e.lo;let h:=smallDegree ids E w d e.hi
                            let both:=gAnd l.result h.result;WithGates.mk both.result (l.gates+h.gates+both.gates)
  let keep:=markedRows test (edgeArray E) [] 0
  (keep.result.toFinset,keep.gates)

theorem trim_bits {n a} (ids : n≤2^a) (E : Finset (Edge n)) (w d : ℕ)
    (small : E.card<2^w) (fit : d+1<2^w) :
    (trimBits ids E w d).1=trimRows E d ∧ (trimBits ids E w d).2≤E.card*(2*degreeGates a w E.card+1) := by
  let test:=fun e : Edge n=>let l:=smallDegree ids E w d e.lo;let h:=smallDegree ids E w d e.hi
                            let both:=gAnd l.result h.result;WithGates.mk both.result (l.gates+h.gates+both.gates)
  have ck (e : Edge n) : (test e).result=decide (localDegree E e.lo≤d ∧ localDegree E e.hi≤d) ∧
      (test e).gates≤2*degreeGates a w E.card+1:=by
    obtain ⟨l,lc⟩:=small_degree ids E w d e.lo small fit
    obtain ⟨h,hc⟩:=small_degree ids E w d e.hi small fit
    exact ⟨by simp [test,gAnd,l,h],by change (smallDegree ..).gates+(smallDegree ..).gates+1≤_;omega⟩
  obtain ⟨eq,c⟩:=marked_rows test (edgeArray E) [] 0 _ (fun e _=>(ck e).2)
  constructor
  · ext e;change e∈(markedRows test (edgeArray E) [] 0).result.toFinset↔_
    rw [eq];simp [trimRows,funext (fun e=>(ck e).1)]
  · simpa only [trimBits,Nat.zero_add,length_edgeArray,test] using c

end MatchingPTAS.Resources.Serial
