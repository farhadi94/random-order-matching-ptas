import MatchingPTAS.CausalCallClock

/-! Every causal computation of the chronological original weighted record
prefix, including all previously finalized selection rules on a fixed old
private tape, is constant on the complete physical clock history fiber. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset ArrivalOrder ClockPrefix
variable {n m K : ℕ}

def earlyBins (K b : ℕ) := (univ : Finset (Fin (K+1))).filter (fun t => t.val<b)

private theorem cut_card (z : Fin m → Fin (K+1)) (b : ℕ) :
    cutLength z b=(univ.filter (fun i => (z i).val<b)).card := by
  classical
  let E := univ.filter (fun i => (z (categorySort z i)).val<b)
  have h : E.map (categorySort z).toEmbedding = univ.filter (fun i => (z i).val<b) := by
    ext i; simp [E]
  calc
    cutLength z b = (E.map (categorySort z).toEmbedding).card := by simp [E,cutLength]
    _ = _ := congrArg Finset.card h

private theorem before_rank (z : Fin m → Fin (K+1)) (j : Fin m) :
    (univ.filter (fun i => categoryKey z i < categoryKey z j)).card=((categorySort z).symm j).val := by
  classical
  have sm := (categoryKey_sort_mono z).strictMono_of_injective ((categoryKey_injective z).comp (categorySort z).injective)
  have h : (Iio ((categorySort z).symm j)).map (categorySort z).toEmbedding =
      univ.filter (fun i => categoryKey z i < categoryKey z j) := by
    ext i
    constructor
    · intro hi
      obtain ⟨l,hl,rfl⟩ := mem_map.mp hi
      have hh := sm (mem_Iio.mp hl)
      simpa using hh
    · intro hi
      refine mem_map.mpr ⟨(categorySort z).symm i,mem_Iio.mpr (sm.lt_iff_lt.mp ?_),by simp⟩
      simpa using (mem_filter.mp hi).2
  rw [←h,card_map,Fin.card_Iio]

theorem physical_prefix_eq (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card))
    (z y : Fin G.records.card → Fin (K+1)) (b : ℕ)
    (same : observe (earlyBins K b) z=observe (earlyBins K b) y) :
    (streamList G (streamOrder z π)).take (cutLength z b)=
      (streamList G (streamOrder y π)).take (cutLength y b) := by
  classical
  have hh (i) := congrFun same i
  have both (i) : ((z i).val<b ↔ (y i).val<b) ∧ ((z i).val<b → z i=y i) := by
    have h := hh i
    by_cases hz : (z i).val<b <;> by_cases hy : (y i).val<b <;>
      simp_all [observe,earlyBins]
    omega
  have ce : cutLength z b=cutLength y b := by
    rw [cut_card,cut_card]
    congr 1; ext i; simp [(both i).1]
  have index (i : Fin G.records.card) (hi : i.val<cutLength z b) : categorySort z i=categorySort y i := by
    let j := categorySort z i
    have zj : (z j).val<b := by
      by_contra! hn
      have hsub : univ.filter (fun l => (z (categorySort z l)).val<b) ⊆ Iio i := by
        intro l hl;apply mem_Iio.mpr;by_contra! h
        exact (not_lt_of_ge (hn.trans (categorySort_monotone z h))) (mem_filter.mp hl).2
      have bound := card_le_card hsub
      rw [Fin.card_Iio] at bound
      exact (not_lt_of_ge bound) hi
    have yj := (both j).1.mp zj
    have kr : (univ.filter (fun u => categoryKey z u<categoryKey z j))=
        univ.filter (fun u => categoryKey y u<categoryKey y j) := by
      ext u; simp only [mem_filter,mem_univ,true_and]
      have eqKey (v) (hv : (z v).val<b) : categoryKey z v=categoryKey y v := by
        simp only [categoryKey,(both v).2 hv]
      constructor
      · intro h; have hu : (z u).val<b := lt_of_le_of_lt (category_of_key_le z u j h.le) zj
        rwa [←eqKey u hu,←eqKey j zj]
      · intro h; have hu : (y u).val<b := lt_of_le_of_lt (category_of_key_le y u j h.le) yj
        rwa [eqKey u ((both u).1.mpr hu),eqKey j zj]
    have rank := congrArg Finset.card kr
    rw [before_rank,before_rank] at rank
    have ij : (categorySort z).symm j=(categorySort y).symm j := Fin.ext rank
    have eq : i=(categorySort y).symm j := by simpa [j] using ij
    exact ((congrArg (categorySort y) eq).trans ((categorySort y).apply_symm_apply j)).symm
  rw [←ce]
  apply List.ext_getElem
  · simp [streamList]
  · intro i hi hy
    have hi' : i<cutLength z b ∧ i<G.records.card := by simpa [streamList,lt_min_iff] using hi
    have si := index ⟨i,hi'.2⟩ hi'.1
    simp [streamList,streamOrder,si]

/-- The machine state, old selectors and the bank are all features of the
same revealed original-record prefix, on any fixed past private tape. -/
theorem physical_fold_eq {A : Type*} (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card))
    (z y : Fin G.records.card → Fin (K+1)) (b : ℕ)
    (same : observe (earlyBins K b) z=observe (earlyBins K b) y)
    (step : A → Record n → A) (initial : A) :
    ((streamList G (streamOrder z π)).take (cutLength z b)).foldl step initial=
      ((streamList G (streamOrder y π)).take (cutLength y b)).foldl step initial := by
  rw [physical_prefix_eq G π z y b same]

end MatchingPTAS.CausalCall
