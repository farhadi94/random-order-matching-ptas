import MatchingPTAS.ResourceSerialEnumerate

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def rawRows {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool)
    (K : ℕ) (S : Finset (Edge n)) : QFormula :=
  ((subsets S).keep (fun q=>q.card≤K)).sum (fun q=>
    mul (mobRows q (fun t=>lit (if f t then 1 else 0)))
      ((verticesEnum (coveredVertices q)).prod (fun v=>lit (pol (localDegree S v)))))

def termRows {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K : ℕ) (S : Finset (Edge n)) : QFormula :=
  mobRows S (fun t=>mul (rawRows pol f K t) (rawRows pol f K t))

theorem rawRows_eval {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K : ℕ) (S : Finset (Edge n)) :
    (rawRows pol f K S).eval=tableScore pol (fun t=>if f t then 1 else 0) K S := by
  simp only [rawRows,EnumRows.sum_eval,eval,mobRows_eval,EnumRows.prod_eval,tableScore]

theorem termRows_eval {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K : ℕ) (S : Finset (Edge n)) :
    (termRows pol f K S).eval=tableCoeff pol (fun t=>if f t then 1 else 0) K S := by
  simp only [termRows,mobRows_eval,eval,rawRows_eval,tableCoeff,pow_two]

theorem rawRows_good {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K D : ℕ) (S : Finset (Edge n)) (size : S.card≤D) :
    Good (tableLeaves pol D) (rawSize D) (rawRows pol f K S) := by
  let A:=tableLeaves pol D
  have z : 0∈A:=by simp [A,tableLeaves]
  have one : 1∈A:=by simp [A,tableLeaves]
  have neg : -1∈A:=by simp [A,tableLeaves]
  have cnt : (S.powerset.filter (fun q=>q.card≤K)).card≤2^D:=(Finset.card_filter_le ..).trans
    (by rw [Finset.card_powerset];exact Nat.pow_le_pow_right (by decide) size)
  have indeg (v : Fin n) : localDegree S v≤D:=(Finset.card_filter_le ..).trans size
  apply (EnumRows.good ((subsets S).keep (fun q=>q.card≤K)) _ A (mobSize D 1+(1+(2*D)*2)+1) (2^D) z one cnt _).1
  intro q hq
  have sq:= (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hq).1)).trans size
  have ma:=mobRows_good q (fun t=>lit (if f t then 1 else 0)) D 1 A z one neg sq
    (fun t _=>⟨le_rfl,by cases f t <;> simp [allLeaves,z,one]⟩)
  have verts:=(card_coveredVertices_le q).trans (Nat.mul_le_mul_left 2 sq)
  have pr:=(EnumRows.good (verticesEnum (coveredVertices q)) (fun v=>lit (pol (localDegree S v))) A 1 (2*D)
    z one verts (fun v _=>⟨le_rfl,by
      change pol (localDegree S v)∈tableLeaves pol D
      apply Finset.mem_insert_of_mem;apply Finset.mem_insert_of_mem;apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (indeg v)))⟩)).2
  exact ⟨Nat.add_le_add_right (Nat.add_le_add ma.size pr.size) _,ma.leaves,pr.leaves⟩

theorem termRows_good {n} (pol : ℕ→ℚ) (f : Finset (Edge n)→Bool) (K D : ℕ) (S : Finset (Edge n)) (size : S.card≤D) :
    Good (tableLeaves pol D) (tableSize D) (termRows pol f K S) := by
  let A:=tableLeaves pol D
  apply mobRows_good S _ D _ A (by simp [A,tableLeaves]) (by simp [A,tableLeaves]) (by simp [A,tableLeaves]) size
  intro t sub
  obtain ⟨len,leaves⟩:=rawRows_good pol f K D t ((Finset.card_le_card sub).trans size)
  refine ⟨?_,leaves,leaves⟩;simp only [nodes];omega


end MatchingPTAS.Resources.Serial
