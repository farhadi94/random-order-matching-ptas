import MatchingPTAS.StageClockLaw

/-! Equal-length clock buckets with an explicit finite denominator. Fixing
any independent past leaves the next digit uniform. Two of its values mark
the two estimator intervals and the remaining values advance the stream. -/
namespace MatchingPTAS.ClockHistory
open Finset
variable {m k : ℕ} {T : Type*} [DecidableEq T]

def bucket (i : Fin (k+2)) : Option Bool :=
  if i.val=0 then some true else if i.val=1 then some false else none

theorem bucket_law (rest : Fin m → Finset T) (h : ∀ i,(rest i).Nonempty)
    (f : (Fin m → Option Bool) → ℝ) :
    let t := k+2
    let q := 1/(t:ℚ)
    let H := fun i => (univ : Finset (Fin (k+2))) ×ˢ rest i
    ∃ (hn : 0≤q) (hab : q+q≤1),
      (∑ ω∈Fintype.piFinset H,f (fun i => bucket (ω i).1))/(Fintype.piFinset H).card =
      Concentration.productMean (fun _ => Concentration.phaseLaw q q hn hn hab) f := by
  classical
  intro t q H
  have tp : (2:ℚ)≤t := by exact_mod_cast (show 2≤t by dsimp [t]; omega)
  have hp : (0:ℚ)<t := by linarith
  have hn : 0≤q := by dsimp [q]; positivity
  have hab : q+q≤1 := by dsimp [q]; rw [← add_div, div_le_one hp]; linarith
  refine ⟨hn,hab,?_⟩
  let one : Fin (k+2) := ⟨1,by omega⟩
  have first (x : Fin (k+2)) : bucket x=some true ↔ x=0 := by
    by_cases h : x.val=0 <;> by_cases h' : x.val=1 <;> simp [bucket,h,h',Fin.ext_iff]
  have second (x : Fin (k+2)) : bucket x=some false ↔ x=one := by
    rw [Fin.ext_iff]
    change (if x.val=0 then some true else if x.val=1 then some false else none)=some false ↔ x.val=1
    split_ifs <;> simp_all
  have sizes (i : Fin m) (v : Fin (k+2)) : (((H i).filter (fun x => x.1=v)).card:ℝ)=(q:ℝ)*(H i).card := by
    have eq : (H i).filter (fun x => x.1=v) = {v} ×ˢ (rest i) := by
      ext ⟨a,b⟩
      by_cases ha : a=v
      · subst a; simp [H]
      · simp [H,ha,Ne.symm ha]
    rw [eq]
    simp [q,t,H,Finset.card_product]
    field_simp
  apply two_interval_law H (fun i => Finset.univ_nonempty.product (h i)) (fun _ x => bucket x.1) q q hn hn hab _ _ f
  · intro i; simpa only [first] using sizes i 0
  · intro i; simpa only [second] using sizes i one

end MatchingPTAS.ClockHistory
