import MatchingPTAS.WeightOfferPrecision

/-! Every merged matching can be compared using two ordinary integers.
Their width is linear in the number of chosen edges and the precision of
the original input. -/
namespace MatchingPTAS.WeightBlocks
open WeightPrecision Finset Resources

private theorem selected_value (S : Finset (Record n)) :
    S.fold max 0 Record.weight=0 ∨ ∃x∈S,S.fold max 0 Record.weight=x.weight := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S fresh ih =>
    rw [fold_insert fresh]
    rcases le_total x.weight (S.fold max 0 Record.weight) with old | keep
    · rw [max_eq_right old];exact ih.imp_right (fun ⟨y,hy,h⟩ => ⟨y,mem_insert_of_mem hy,h⟩)
    · rw [max_eq_left keep];exact Or.inr ⟨x,mem_insert_self ..,rfl⟩

theorem lower_fraction (G : GraphInput n) (hb : 1<b) (B : ℕ) (original : ∀x∈G.records,recordBound B x)
    (A : Labeled n) (u : Packet b n) (obs : u∈(packets G b A).support) (e : Edge n) :
    let S := offered hb u.keys (lookup u)
    ∃F : Fraction,F.val=WeightDecoded.lower S e ∧ Fits (decodedWidth b B) F.num ∧ Fits (decodedWidth b B) F.den := by
  intro S
  obtain h | ⟨x,hx,eq⟩ := selected_value (S.filter (fun y => y.edge=e))
  · have h₀ : WeightDecoded.lower S e=0 := h
    refine ⟨⟨0,1,by decide⟩,by simp [Fraction.val,h₀],by dsimp [Fits];positivity,?_⟩
    exact Nat.one_lt_two_pow (by dsimp [decodedWidth];omega)
  · have h₁ : WeightDecoded.lower S e=x.weight := eq
    simpa only [h₁] using offered_fraction G hb B original A u obs x (mem_filter.mp hx).1

theorem matching_accumulator (G : GraphInput n) (hb : 1<b) (B : ℕ) (original : ∀x∈G.records,recordBound B x)
    (A : Labeled n) (u : Packet b n) (obs : u∈(packets G b A).support)
    (M : Finset (Edge n)) (matchM : IsMatching M) :
    let S := offered hb u.keys (lookup u)
    let width := decodedWidth b B*n+(Nat.log 2 n+1)
    ∃ F : Fraction,F.val=weight (WeightDecoded.lower S) M ∧ Fits width F.num ∧ Fits width F.den := by
  classical
  intro S width
  let term (e : Edge n) := (lower_fraction G hb B original A u obs e).choose
  have known (e : Edge n) := (lower_fraction G hb B original A u obs e).choose_spec
  let xs := M.toList.map term
  have eq : (total xs).val=weight (WeightDecoded.lower S) M := by
    rw [total_val]
    simp only [xs,List.map_map]
    have vals : (fun e => (term e).val)=WeightDecoded.lower S := funext (fun e => (known e).1)
    change (M.toList.map (fun e => (term e).val)).sum=_
    rw [vals];simp [weight]
  have bounded (x : Fraction) (hx : x∈xs) : x.num<2^decodedWidth b B ∧ x.den<2^decodedWidth b B := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx;exact (known e).2
  have fit := total_fits xs (decodedWidth b B) bounded
  have size : xs.length≤n := by simpa [xs] using WeightAssembly.comparator_size M matchM
  have wide : decodedWidth b B*xs.length+(Nat.log 2 xs.length+1) ≤ width := by
    dsimp [width];gcongr
  have top := Nat.pow_le_pow_right (n:=2) (by decide) wide
  exact ⟨total xs,eq,fit.1.trans_le top,fit.2.trans_le top⟩

end MatchingPTAS.WeightBlocks
