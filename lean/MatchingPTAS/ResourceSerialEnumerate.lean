import MatchingPTAS.ResourceSerialQueries

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

/-- A known enumeration of the finite set. The permutation certificate is
erased. Layout depends only on actual support rows or their vertices. -/
structure EnumRows {α : Type*} (s : Finset α) where
  rows : List α
  perm : rows.Perm s.toList

theorem EnumRows.mem {α : Type*} {s : Finset α} (r : EnumRows s) (x : α) : x∈r.rows↔x∈s:=by
  simpa using (r.perm.mem_iff (a:=x))

theorem EnumRows.len {α : Type*} {s : Finset α} (r : EnumRows s) : r.rows.length=s.card:=by simpa using r.perm.length_eq

def subsets {n} (S : Finset (Edge n)) : EnumRows S.powerset where
  rows:=supports S
  perm:=by
    have exactSet : (supports S).toFinset=S.powerset:=by ext; simpa [support_member]
    have distinct : (supports S).Nodup:=by
      apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(↑(supports S) : Multiset (Finset (Edge n))))).mp
      change (supports S).toFinset.card=(supports S).length
      rw [exactSet,Finset.card_powerset,support_length]
    exact (List.perm_ext_iff_of_nodup distinct (Finset.nodup_toList _)).mpr (by intro x;simp [support_member])

def EnumRows.keep {α : Type*} {s : Finset α} (r : EnumRows s) (p : α→Prop) [DecidablePred p] : EnumRows (s.filter p) where
  rows:=r.rows.filter (fun x=>decide (p x))
  perm:=by
    have old:=r.perm.nodup_iff.mpr (Finset.nodup_toList _)
    apply (List.perm_ext_iff_of_nodup (old.filter _) (Finset.nodup_toList _)).mpr
    intro x;simp [r.mem x]

def verticesEnum {n} (S : Finset (Fin n)) : EnumRows S where
  rows:=S.sort (·≤·)
  perm:=Finset.sort_perm_toList ..

def EnumRows.sum {α : Type*} {s : Finset α} (r : EnumRows s) (f : α→QFormula) := foldSum (r.rows.map f)
def EnumRows.prod {α : Type*} {s : Finset α} (r : EnumRows s) (f : α→QFormula) := foldProd (r.rows.map f)

theorem EnumRows.sum_eval {α : Type*} {s : Finset α} (r : EnumRows s) (f : α→QFormula) :
    (r.sum f).eval=∑j∈s,(f j).eval:=by
  rw [EnumRows.sum,QFormula.sum_eval,List.map_map]
  exact ((r.perm.map (eval ∘ f)).sum_eq).trans (Finset.sum_map_toList _ _)

theorem EnumRows.prod_eval {α : Type*} {s : Finset α} (r : EnumRows s) (f : α→QFormula) :
    (r.prod f).eval=∏j∈s,(f j).eval:=by
  rw [EnumRows.prod,QFormula.prod_eval,List.map_map]
  exact ((r.perm.map (eval ∘ f)).prod_eq).trans (Finset.prod_map_toList _ _)

theorem EnumRows.good {α : Type*} {s : Finset α} (r : EnumRows s) (f : α→QFormula) (A : Finset ℚ) (H R : ℕ)
    (base0 : 0∈A) (base1 : 1∈A) (count : s.card≤R) (ok : ∀i∈s,Good A H (f i)) :
    Good A (1+R*(H+1)) (r.sum f) ∧ Good A (1+R*(H+1)) (r.prod f) := by
  let xs:=r.rows.map f
  have all (e : QFormula) (h:e∈xs) : Good A H e:=by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h;exact ok x ((r.mem x).mp hx)
  obtain ⟨sum,prod⟩:=fold_sizes xs H (fun e h=>(all e h).size)
  obtain ⟨sl,pl⟩:=fold_leaves (·∈A) base0 base1 xs (fun e h=>(all e h).leaves)
  have len : xs.length≤R:=by simpa only [xs,List.length_map,r.len] using count
  have up:=Nat.add_le_add_left (Nat.mul_le_mul_right (H+1) len) 1
  exact ⟨⟨sum.trans up,sl⟩,⟨prod.trans up,pl⟩⟩

def mobRows {n} (S : Finset (Edge n)) (f : Finset (Edge n)→QFormula) :=
  (subsets S).sum (fun t=>mul (lit ((-1:ℚ)^(S\t).card)) (f t))

theorem mobRows_eval {n} (S : Finset (Edge n)) (f : Finset (Edge n)→QFormula) :
    (mobRows S f).eval=coeff (fun s=>(f s).eval) S:=by simp only [mobRows,EnumRows.sum_eval,eval,coeff]

theorem mobRows_good {n} (s : Finset (Edge n)) (f : Finset (Edge n)→QFormula) (D H : ℕ) (A : Finset ℚ)
    (z : 0∈A) (one : 1∈A) (neg : -1∈A) (size : s.card≤D) (ok : ∀t⊆s,Good A H (f t)) :
    Good A (mobSize D H) (mobRows s f) := by
  have cnt : s.powerset.card≤2^D:=by rw [Finset.card_powerset];exact Nat.pow_le_pow_right (by decide) size
  have result:=((subsets s).good (fun t=>mul (lit ((-1:ℚ)^(s\t).card)) (f t)) A (H+2) (2^D)
    z one cnt (by
      intro t ht
      obtain ⟨bound,leaves⟩:=ok t (Finset.mem_powerset.mp ht)
      refine ⟨by simp [nodes];omega,?_,leaves⟩
      rcases neg_one_pow_eq_or ℚ (s\t).card with sign|sign
      · simpa only [allLeaves,sign] using one
      · simpa only [allLeaves,sign] using neg)).1
  simpa [mobRows,mobSize,Nat.add_assoc] using result

end MatchingPTAS.Resources.Serial
