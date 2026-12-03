import MatchingPTAS.WeightLiveBank
import MatchingPTAS.WeightTaggedMerge

/-! Building an actual feasible matching from the labeled outputs of all
finally live blocks. Each inferred original weight is rounded downward. -/
namespace MatchingPTAS.WeightBlocks
open Finset WeightAssembly
variable {n b : ℕ}

noncomputable def rescale (b : ℕ) (hb : 1 < b) (k : Key b) (x : Record n) : Record n :=
  ⟨x.edge,x.weight*(b:ℚ)^((k.1:ℤ)+(b:ℤ)*k.2+1)/b,
    div_pos (mul_pos x.positive (zpow_pos (by exact_mod_cast (show 0<b by omega)) _))
      (by exact_mod_cast (show 0<b by omega))⟩

theorem out_value (G : GraphInput n) {b : ℕ} (hb : 1 < b) (k : Key b) {x : Record n}
    (hx : x ∈ (input G b k.1 k.2).records) :
    x.edge ∈ G.edges ∧ WeightModel.blockId b k.1 G.w x.edge=k.2 ∧
    WeightClasses.kept b k.1 (Int.log b (G.w x.edge:ℝ)) ∧
    ((rescale b hb k x).weight:ℝ)=rounded b k.1 G.w x.edge := by
  obtain ⟨he,hw⟩ := ((input G b k.1 k.2).mem_records x).mp hx
  obtain ⟨hg,ha⟩ := mem_filter.mp he
  obtain ⟨hkeep,id⟩ := (accepts_spec _ _ _ _).mp ha
  have h := (integer_bounds G hb k.1 k.2 x.edge he).2.2
  refine ⟨hg,id,WeightModel.rat_log_cast hb _ ▸ hkeep,?_⟩
  change x.weight= ((units b k.1 k.2 (G.w x.edge)):ℚ) at hw
  simp only [rescale,hw,Rat.cast_div,Rat.cast_mul,Rat.cast_zpow,Rat.cast_natCast]
  exact h.symm

noncomputable def fromOffset (K : Finset (Key b)) (out : Key b → Finset (Record n)) (i : Fin b) :=
  (K.filter (fun k => k.1=i)).biUnion (fun k => UnknownLength.edgeSet (out k))

theorem listed (K : Finset (Key b)) (out : Key b → Finset (Record n)) (i : Fin b) :
    (edgeList K out i).toFinset=fromOffset K out i := by
  ext e
  simp only [edgeList,List.mem_toFinset,List.mem_map,fromOffset,mem_biUnion,mem_filter,UnknownLength.edgeSet,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨k,hk,hi,x,hx,rfl⟩ := (tag_mem K out i p).mp hp
    exact ⟨k,⟨hk,hi⟩,x,hx,rfl⟩
  · rintro ⟨k,⟨hk,hi⟩,x,hx,rfl⟩
    exact ⟨(x.edge,k.2),(tag_mem K out i _).mpr ⟨k,hk,hi,x,hx,rfl⟩,rfl⟩

noncomputable def choices (K : Finset (Key b)) (out : Key b → Finset (Record n)) :=
  (univ : Finset (Fin b)).toList.map (fun i => WeightMerge.greedy WeightModel.ends (edgeList K out i))

theorem band_eq (G : GraphInput n) (hb : 1 < b) (K : Finset (Key b))
    (out : Key b → Finset (Record n))
    (phys : ∀ k ∈ K, out k ⊆ (input G b k.1 k.2).records) (i : Fin b) (j : ℤ) :
    (fromOffset K out i).filter (fun e => WeightModel.blockId b i G.w e=j) =
      if (i,j) ∈ K then UnknownLength.edgeSet (out (i,j)) else ∅ := by
  classical
  ext e; constructor
  · intro he
    obtain ⟨h,assign⟩ := mem_filter.mp he
    obtain ⟨⟨i',j'⟩,hk,he⟩ := mem_biUnion.mp h
    obtain ⟨hk,eq⟩ := mem_filter.mp hk
    change i'=i at eq; subst i'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have val := (out_value G hb (i,j') (phys _ hk hx)).2.1
    have eq : j'=j := val.symm.trans assign
    subst j'
    rw [if_pos hk]; exact mem_image_of_mem _ hx
  · split_ifs with hk
    · intro he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨hk,rfl⟩,mem_image_of_mem _ hx⟩,?_⟩
      exact (out_value G hb (i,j) (phys _ hk hx)).2.1
    · simp

theorem available_live (G : GraphInput n) (hb : 1 < b) (hn : 0<n) (P : Finset (Edge n))
    (hp : P ⊆ G.edges) (i : Fin b) (j : ℤ) (e : Edge n)
    (he : e ∈ (available b i (maximum G:ℝ) G.w P).filter (fun e => WeightModel.blockId b i G.w e=j)) :
    (i,j) ∈ live G b ∧ e ∈ (input G b i j).edges := by
  classical
  obtain ⟨ha,id⟩ := mem_filter.mp he
  obtain ⟨hP,hkeep,heavy⟩ := mem_filter.mp ha
  have hG := hp hP
  let x : Record n := ⟨e,G.w e,G.positive e hG⟩
  have hx : x ∈ G.records := (G.mem_records x).mpr ⟨hG,rfl⟩
  have accepts : accepts b i j x.weight := (accepts_spec _ _ _ _).mpr ⟨WeightModel.rat_log_cast hb _ ▸ hkeep,id⟩
  have range := WeightClasses.real_block_range hb i (by exact_mod_cast G.positive e hG : 0 < (G.w e:ℝ)) hkeep
  change WeightClasses.block b i (Int.log b (G.w e))=j at id
  rw [WeightModel.rat_log_cast hb,id] at range
  refine ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,(mem_hits _ _).mpr accepts⟩,?_⟩,mem_filter.mpr ⟨hG,accepts⟩⟩
  apply decide_eq_true
  rw [mul_comm ((b:ℝ)*n)]
  exact (div_lt_iff₀ (show 0 < (b:ℝ)*n by positivity)).mp (heavy.trans range.2)

theorem weight_cap_by_opt (G : GraphInput n) : (maximum G:ℝ) ≤ total G.w (optimumMatching G.edges G.w) := by
  have hw := optimumMatching_spec G.edges G.w
  have nonneg : 0 ≤ weight G.w (optimumMatching G.edges G.w) :=
    sum_nonneg (fun e he => (G.positive e (hw.1.1 he)).le)
  have maxBound : maximum G ≤ weight G.w (optimumMatching G.edges G.w) := by
    refine (fold_max_le _).mpr ⟨nonneg,fun x hx => ?_⟩
    obtain ⟨he,hh⟩ := (G.mem_records x).mp hx
    have H := hw.2 {x.edge} ⟨singleton_subset_iff.mpr he,by intro _ a ha c hc _ _; simp_all⟩
    simpa [weight,hh] using H
  have cast : (weight G.w (optimumMatching G.edges G.w):ℝ)=total G.w (optimumMatching G.edges G.w) :=
    map_sum (Rat.castHom ℝ) G.w _
  rw [←cast]; exact Rat.cast_le.mpr maxBound

noncomputable def offered (hb : 1 < b) (K : Finset (Key b)) (out : Key b → Finset (Record n)) : Finset (Record n) :=
  K.biUnion (fun k => (out k).image (rescale b hb k))

noncomputable def finishOffered (hb : 1<b) (K : Finset (Key b)) (out : Key b → Finset (Record n)) :=
  WeightDecoded.heaviest (WeightDecoded.lower (offered hb K out)) (choices K out)

def labelGood (G : GraphInput n) (ε : ℝ) (S : Finset (Record n)) : Prop :=
  S ⊆ G.records ∧ G.good ε (UnknownLength.edgeSet S)

private theorem sum_round (G : GraphInput n) (hb : 1 < b) (i : Fin b) (j : ℤ) (Q : Finset (Edge n))
    (sub : Q ⊆ (input G b i j).edges) :
    (∑ e ∈ Q, rounded b i G.w e)=(weight (input G b i j).w Q:ℝ)*(scale b i j/b) := by
  rw [show (weight (input G b i j).w Q:ℝ) = ∑ e ∈ Q, ((input G b i j).w e:ℝ)
    from map_sum (Rat.castHom ℝ) (input G b i j).w Q, sum_mul]
  apply sum_congr rfl
  intro e he
  rw [(integer_bounds G hb i j e (sub he)).2.2]
  simp only [input,Rat.cast_natCast]
  ring

/-- Given the bounded-weight success events for the finally live keys,
the original EOF decoder returns a physical (1−11/b)-approximation. -/
theorem all_good (G : GraphInput n) (hb : 20 ≤ b) (hn : 0<n) (out : Key b → Finset (Record n))
    (good : ∀ k ∈ live G b, labelGood (input G b k.1 k.2) (5/(b:ℝ)) (out k)) :
    G.good (11/(b:ℝ)) (finishOffered (by omega) (live G b) out) := by
  classical
  have hb1 : 1 < b := by omega
  have hbR : (20:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  let P := optimumMatching G.edges G.w
  let K := live G b
  let S := offered hb1 K out
  let M := fun i => fromOffset K out i
  have hP := (optimumMatching_spec G.edges G.w).1
  have phys : ∀ k ∈ K, out k ⊆ (input G b k.1 k.2).records := fun k h => (good k h).1
  have source (i : Fin b) (e : Edge n) (he : e ∈ M i) : ∃ k ∈ K, k.1=i ∧ ∃ x ∈ out k, x.edge=e := by
    obtain ⟨k,hk,he⟩ := mem_biUnion.mp he
    obtain ⟨x,hx,eq⟩ := mem_image.mp he
    exact ⟨k,(mem_filter.mp hk).1,(mem_filter.mp hk).2,x,hx,eq⟩
  have sub (i : Fin b) : M i ⊆ G.edges := by
    intro e he
    obtain ⟨k,hk,_,x,hx,rfl⟩ := source i e he
    exact (out_value G hb1 k (phys k hk hx)).1
  have kept (i : Fin b) (e : Edge n) (he : e ∈ M i) : WeightClasses.kept b i (Int.log b (G.w e:ℝ)) := by
    obtain ⟨k,hk,rfl,x,hx,rfl⟩ := source i e he
    exact (out_value G hb1 k (phys k hk hx)).2.2.1
  have band := band_eq G hb1 K out phys
  have matchBand (i : Fin b) (j : ℤ) : IsMatching ((M i).filter (fun e => WeightModel.blockId b i G.w e=j)) := by
    rw [band]; split_ifs with hk
    · exact (good _ hk).2.1.2
    · intro v a ha; simp at ha
  let C := fun i : Fin b => available b i (maximum G:ℝ) G.w P
  have approx (i : Fin b) (j : ℤ) : (1-5/(b:ℝ))*(∑ e ∈ (C i) with WeightModel.blockId b i G.w e=j, rounded b i G.w e) ≤
      ∑ e ∈ M i with WeightModel.blockId b i G.w e=j, rounded b i G.w e := by
    rw [band]
    let Q := (C i).filter (fun e => WeightModel.blockId b i G.w e=j)
    by_cases hk : (i,j) ∈ K
    · rw [if_pos hk]
      have hg := (good _ hk).2
      have hQ : Feasible (input G b i j).edges Q := ⟨fun e he => (available_live G hb1 hn P hP.1 i j e he).2,
        hP.2.mono ((filter_subset _ _).trans (filter_subset _ _))⟩
      change _ * (∑ e ∈ Q, _) ≤ _
      rw [sum_round G hb1 i j Q hQ.1,sum_round G hb1 i j _ hg.1.1,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (zpow_pos hb0 _).le hb0.le)
      apply le_trans _ hg.2
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((div_le_iff₀ hb0).mpr (by linarith)))
      exact Rat.cast_le.mpr ((optimumMatching_spec _ _).2 Q hQ)
    · have hQ : Q=∅ := eq_empty_iff_forall_notMem.mpr (fun e he => hk (available_live G hb1 hn P hP.1 i j e he).1)
      change _ * (∑ e ∈ Q, _) ≤ _
      simp [hk,hQ]
  have nonneg : 0 ≤ (maximum G:ℝ) := by exact_mod_cast (le_fold_max _).mpr (Or.inl (le_rfl : (0:ℚ) ≤ 0))
  have ls (i) : (edgeList K out i).toFinset=M i := listed K out i
  have tag (k) (hk : k ∈ K) (x) (hx : x ∈ out k) := (out_value G hb1 k (phys k hk hx)).2.1
  have physicalSort (i : Fin b) := sorted_merge G.w i K out tag
  obtain ⟨i,hS,hweight⟩ := arbitrary_weight_reduction hb hn G.edges P G.w hP.1 hP.2 G.positive (maximum G:ℝ)
    nonneg (weight_cap_by_opt G) (edgeList K out)
    (by simpa only [listed] using sub)
    (fun i e he => kept i e ((ls i) ▸ List.mem_toFinset.mpr he))
    (by simpa only [listed] using matchBand) (by simpa only [listed] using approx)
  let D := WeightMerge.greedy WeightModel.ends (edgeList K out i)
  rw [physicalSort i] at hS hweight
  have hD : D ⊆ M i := (ls i) ▸ WeightMerge.greedy_sub WeightModel.ends (edgeList K out i)
  have choice : D ∈ choices K out := List.mem_map.mpr ⟨i,mem_toList.mpr (mem_univ i),rfl⟩
  have valid (B) (hB : B ∈ choices K out) : Feasible (UnknownLength.edgeSet S) B := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hB
    refine ⟨?_,(WeightModel.matching_iff _).mp (WeightMerge.greedy_matching _ _)⟩
    intro e he
    have h : e ∈ M j := (ls j) ▸ WeightMerge.greedy_sub WeightModel.ends (edgeList K out j) he
    obtain ⟨k,hk,_,x,hx,rfl⟩ := source j e h
    exact mem_image.mpr ⟨rescale b hb1 k x,mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ hx⟩,rfl⟩
  have sound : ∀ x ∈ S, x.edge ∈ G.edges ∧ x.weight ≤ G.w x.edge := by
    intro x hx
    obtain ⟨k,hk,hy⟩ := mem_biUnion.mp hx
    obtain ⟨y,hsrc,rfl⟩ := mem_image.mp hy
    have h := out_value G hb1 k (phys k hk hsrc)
    refine ⟨h.1,(Rat.cast_le (K:=ℝ)).mp ?_⟩
    rw [h.2.2.2]
    exact (rounded_bounds hb1 k.1 G.w y.edge (G.positive _ h.1) h.2.2.1).2
  have offer (e) (he : e ∈ D) : ∃ x ∈ S, x.edge=e ∧ (1-1/(b:ℝ))*(G.w e:ℝ) ≤ (x.weight:ℝ) := by
    obtain ⟨k,hk,_,x,hx,rfl⟩ := source i e (hD he)
    have h := out_value G hb1 k (phys k hk hx)
    refine ⟨rescale b hb1 k x,mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ hx⟩,rfl,?_⟩
    rw [h.2.2.2]
    exact (rounded_bounds hb1 k.1 G.w x.edge (G.positive _ h.1) h.2.2.1).1
  have done := WeightDecoded.from_offered_candidate G S (choices K out) D choice (1-1/(b:ℝ)) sound valid offer
  refine ⟨done.1,?_⟩
  have cast (A : Finset (Edge n)) : (weight G.w A:ℝ)=total G.w A := map_sum (Rat.castHom ℝ) G.w _
  change (1-11/(b:ℝ))*(weight G.w P:ℝ) ≤ (weight G.w (finishOffered hb1 K out):ℝ)
  rw [cast,cast]
  apply le_trans _ done.2
  have nonnegP := nonneg.trans (weight_cap_by_opt G)
  apply le_trans _ (mul_le_mul_of_nonneg_left hweight (sub_nonneg.mpr ((div_le_iff₀ hb0).mpr (by linarith : (1:ℝ) ≤ 1*b))))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ nonnegP
  have hbb : 0 ≤ (1/(b:ℝ))*(10/(b:ℝ)) := by positivity
  calc
    1-11/(b:ℝ) = (1-1/(b:ℝ))*(1-10/(b:ℝ))-(1/(b:ℝ))*(10/(b:ℝ)) := by ring
    _ ≤ _ := sub_le_self _ hbb

end MatchingPTAS.WeightBlocks
