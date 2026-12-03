import MatchingPTAS.ResourceSerialEndpointRows
import MatchingPTAS.ResourceSerialAddressedScore

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

/-- An explicit local-degree word from the current sublist, without
inspecting any original edge outside the candidate tuple. -/
def degreeWord {n v} (ids:n≤2^v) (b:ℕ) (rows:List (Edge n)) (x:Fin n) :=
  let hit:=markedRows (incidence ids x) rows [] 0
  let cnt:=countRows b hit.result (zero b) 0
  WithGates.mk cnt.result (hit.gates+cnt.gates)

theorem degree_word {n v} (ids:n≤2^v) (b:ℕ) (rows:List (Edge n)) (x:Fin n)
    (nd:rows.Nodup) (safe:rows.length<2^b) :
    val (degreeWord ids b rows x).result=localDegree rows.toFinset x ∧
    (degreeWord ids b rows x).gates≤rows.length*(6*v+1+5*b):=by
  let hit:=markedRows (incidence ids x) rows [] 0
  obtain ⟨eq,bill⟩:=marked_rows (incidence ids x) rows [] 0 (6*v+1) (fun e _=>(incidence_spec ids x e).2.le)
  have matchRows:hit.result=rows.filter (fun e=>decide (e.lo=x ∨ e.hi=x)):=by
    simpa [hit,funext (fun e=>(incidence_spec ids x e).1)] using eq
  have len:hit.result.length=localDegree rows.toFinset x:=by
    rw [matchRows,←List.toFinset_card_of_nodup (nd.filter _)]
    unfold localDegree;congr 1;ext e;simp
  have short:hit.result.length≤rows.length:=by rw [matchRows];exact List.length_filter_le ..
  obtain ⟨result,cost⟩:=count_rows hit.result b (zero b) 0 (by simpa using short.trans_lt safe)
  refine ⟨(by simpa [degreeWord,hit] using result.trans (by simp [len])),?_⟩
  have fee:hit.gates≤rows.length*(6*v+1):=by simpa [hit] using bill
  change hit.gates+(countRows b hit.result (zero b) 0).gates≤_
  rw [cost,Nat.zero_add];exact (Nat.add_le_add fee (Nat.mul_le_mul_right _ short)).trans_eq (by ring)

def fieldCost (D v p:ℕ) :=D*(6*v+1+5*(D+1))+8*(D+1)*tripleWidth p

def degreeLiteral {n v} (ids:n≤2^v) (D p:ℕ) (pol:ℕ→ℚ) (rows:List (Edge n)) (x:Fin n) :=
  let deg:=degreeWord ids (D+1) rows x
  let lit:=readPublic D (val deg.result) (fun i=>fractionBits p (pol i).num (pol i).den)
  WithGates.mk (val deg.result,lit.result) (deg.gates+lit.gates)

theorem degree_literal {n v} (ids:n≤2^v) (D p:ℕ) (pol:ℕ→ℚ) (rows:List (Edge n)) (x:Fin n)
    (nd:rows.Nodup) (len:rows.length≤D) :
    let query:=degreeLiteral ids D p pol rows x;let d:=localDegree rows.toFinset x
    query.result.1=d ∧ query.result.2=(formulaBits p (.lit (pol d))).result ∧
      query.gates≤fieldCost D v p:=by
  intro query d
  let degree:=degreeWord ids (D+1) rows x
  obtain ⟨value,cost⟩:=degree_word ids (D+1) rows x nd (len.trans_lt ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self))
  have bound:d≤D:=(Finset.card_filter_le ..).trans ((List.toFinset_card_le _).trans len)
  obtain ⟨word,work⟩:=read_public D (val degree.result) (fun i=>fractionBits p (pol i).num (pol i).den)
  have eq:val degree.result=d:=value
  exact ⟨eq,word.trans (by rw [eq,min_eq_left bound];rfl),Nat.add_le_add (cost.trans (Nat.mul_le_mul_right _ len)) work⟩

/-- Control masks are subsets of a list already put into its physical
endpoint order. The proof of nodup means each list is already a
lossless representation of the corresponding Finset. -/
def orderedMasks {n v} (ids:n≤2^v) (xs:List (Edge n)) :=
  let bank:=orderRows ids xs
  let masks:=bank.result.sublists
  WithGates.mk masks (bank.gates+(masks.map (fun l=>l.length*(2*v+1)+1)).sum)
def maskCost (D v:ℕ):=D^2*(6*(v+v))+2^D*(D*(2*v+1)+1)

theorem ordered_masks {n v} (ids:n≤2^v) (xs:List (Edge n)) (D:ℕ) (nd:xs.Nodup) (len:xs.length≤D) :
    let ms:=orderedMasks ids xs
    ms.result.map List.toFinset=supports xs.toFinset ∧ (∀q∈ms.result,q.Nodup ∧ q.length≤D ∧ q.toFinset⊆xs.toFinset) ∧
    ms.result.length≤2^D ∧ ms.gates≤maskCost D v:=by
  intro ms
  have ord:=(edge_rows ids xs nd)
  let sorted:=(orderRows ids xs).result
  have perm:sorted.Perm xs:=by rw [show sorted=_ from (order_rows ids xs).1];exact List.perm_insertionSort ..
  have sz:sorted.length≤D:=perm.length_eq.trans_le len
  have sub q (h:q∈ms.result):q.Sublist sorted:=List.mem_sublists.mp h
  have count:ms.result.length≤2^D:=by change sorted.sublists.length≤_;rw [List.length_sublists];exact Nat.pow_le_pow_right (by decide) sz
  refine ⟨by simp only [ms,orderedMasks,ord,supports],?_,count,?_⟩
  · intro q h
    have ss:=sub q h
    refine ⟨ss.nodup (perm.nodup_iff.mpr nd),ss.length_le.trans sz,?_⟩
    intro e he;exact List.mem_toFinset.mpr (perm.mem_iff.mp (ss.subset (List.mem_toFinset.mp he)))
  · have c:=(order_rows ids xs).2
    have z:=sums_le ms.result (fun l=>l.length*(2*v+1)+1) (D*(2*v+1)+1)
      (fun l hl=>Nat.add_le_add_right (Nat.mul_le_mul_right _ ((sub l hl).length_le.trans sz)) _)
    exact Nat.add_le_add (c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len 2))) (z.trans (Nat.mul_le_mul_right _ count))
end MatchingPTAS.Resources.Serial
