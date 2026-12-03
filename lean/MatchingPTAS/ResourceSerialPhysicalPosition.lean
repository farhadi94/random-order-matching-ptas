import MatchingPTAS.ResourceSerialPhysicalTerm

namespace MatchingPTAS.Resources.Serial

def gatheredRows {n j w} (es:List (Edge n)) (digits:Fin j→Word w) :=
  (List.finRange j).filterMap (fun i=>(readCell (digits i) es 0 0).result)

def physicalPosition {n v w} (ids:n≤2^v) (es:List (Edge n)) (D K C l j:ℕ) (pol:ℕ→ℚ)
    (test:Finset (Edge n)→WithGates Bool) (rate:Word w) (z:Fin (es.length^j)) :=
  let ds:=tupleCheck (w:=w) z
  if ds.2.1 then
    let term:=physicalTerm ids (gatheredRows es ds.1) D l K C j pol test rate
    WithGates.mk term.result (ds.2.2+(gather es ds.1).2+term.gates)
  else ⟨(false,fromNat w 0),ds.2.2⟩

theorem physical_position {n v w} (ids:n≤2^v) (es:List (Edge n)) (D K C l j:ℕ) (pol:ℕ→ℚ)
    (test:Finset (Edge n)→WithGates Bool) (rate:Word w) (z:Fin (es.length^j)) (jfit:j≤D):
    let next:=physicalPosition ids es D K C l j pol test rate z;let old:=cachedPosition ids es D K C l j pol test rate z
    next.result=old.result ∧ next.gates≤old.gates+templatePositionCost D v l:=by
  let ds:=tupleCheck (w:=w) z
  let xs:=gatheredRows es ds.1
  have len:xs.length≤D:=by
    unfold xs gatheredRows;exact (List.length_filterMap_le _ (List.finRange j)).trans (by simpa using jfit)
  have t:=physical_term ids xs D l K C j pol test rate len
  dsimp only [physicalPosition,cachedPosition]
  split
  · exact ⟨t.1,(Nat.add_le_add_left t.2 _).trans_eq (Nat.add_assoc ..).symm⟩
  · exact ⟨rfl,Nat.le_add_right ..⟩

end MatchingPTAS.Resources.Serial
