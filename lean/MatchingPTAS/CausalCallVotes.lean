import MatchingPTAS.CausalCallTags

/-! Exposing old random hash values for every original label is consistent
with later freezes. The operational per-edge vote mechanism uses one fresh
independent ticket per frozen rule, then applies the rule's prior-tag gate. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration
open scoped Classical
variable {n k : ℕ}

def bitAgree (c : ℕ) (a b : Vector Bool k) : Prop := ∀j : Fin k,j.val<c→a[j.val]=b[j.val]

def readsEarlier (test : Fin k→Vector Bool k→Record n→Bool) : Prop :=
  ∀j a b x,bitAgree j.val a b→test j a x=test j b x

def ticketLaw (rates : Fin k→ℕ→ℚ) (rules : Vector (Option (Departure n)) k)
    (x : Record n) (j : Fin k) : PMF Bool :=
  match rules[j.val] with
  | none=>PMF.pure false
  | some f=>coin (suffixChance (rates j) f x.edge)

def ticketStep (permit : Fin k→Vector Bool k→Record n→Bool) (rules : Vector (Option (Departure n)) k)
    (x : Record n) (j : Fin k) (s : Vector Bool k) (yes : Bool) : Vector Bool k :=
  if (rules[j.val]).isSome && permit j s x then s.set j.val yes else s

theorem vote_one_ticket (permit : Fin k→Vector Bool k→Record n→Bool) (rates : Fin k→ℕ→ℚ)
    (rules : Vector (Option (Departure n)) k) (x : Record n) (j : Fin k) (s : Vector Bool k) :
    voteOne permit rates rules x s j=(ticketLaw rates rules x j).map (ticketStep permit rules x j s) := by
  cases h : rules[j.val] with
  | none=>simp [voteOne,ticketLaw,ticketStep,h,PMF.map]
  | some f=>
    by_cases yes : permit j s x
    · simp only [voteOne,ticketLaw,h,yes,if_true]
      congr 1
      funext v
      simp [ticketStep,h,yes]
    · simp [voteOne,ticketLaw,ticketStep,h,yes,PMF.map,Function.comp_def]

def voteBits (permit : Fin k→Vector Bool k→Record n→Bool) (rules : Vector (Option (Departure n)) k)
    (x : Record n) (t : Fin k→Bool) : Vector Bool k :=
  (List.finRange k).foldl (fun s j=>ticketStep permit rules x j s (t j)) (Vector.replicate k false)

theorem operational_votes (permit : Fin k→Vector Bool k→Record n→Bool) (rates : Fin k→ℕ→ℚ)
    (rules : Vector (Option (Departure n)) k) (x : Record n) (out : Vector Bool k) :
    ((voteSet permit rates rules x) out).toReal=productMean (ticketLaw rates rules x)
       (fun t=>if voteBits permit rules x t=out then (1:ℝ) else 0) := by
  have first := chronological_fold (ticketLaw rates rules x) (ticketStep permit rules x)
    (List.finRange k) (PMF.pure (Vector.replicate k false))
  rw [PMF.pure_bind] at first
  unfold voteSet
  simp_rw [vote_one_ticket]
  rw [first]
  have uniq : Function.Injective (fun i : Fin (List.finRange k).length=>(List.finRange k)[i.val]) := by
    intro i j he
    exact Fin.ext ((List.nodup_finRange k).getElem_inj_iff.mp he)
  have prob:=chronological_table (List.finRange k) id uniq (ticketLaw rates rules x) (ticketStep permit rules x)
    (Vector.replicate k false) out
  simp only [id_eq] at prob
  apply prob.trans
  congr 1
  funext t
  by_cases h : voteBits permit rules x t=out <;> unfold voteBits at h ⊢ <;> simp [h]

private theorem get_ticket (permit : Fin k→Vector Bool k→Record n→Bool) (rules : Vector (Option (Departure n)) k)
    (x : Record n) (j i : Fin k) (s : Vector Bool k) (yes : Bool) :
    (ticketStep permit rules x j s yes)[i.val]=
      if i=j ∧ (rules[j.val]).isSome ∧ permit j s x then yes else s[i.val] := by
  by_cases eq : i=j
  · subst i;simp [ticketStep];split <;> simp_all
  · have ne : j.val≠i.val := fun h=>eq (Fin.ext h.symm)
    simp [ticketStep,eq];split <;> simp_all

theorem persistent_votes (permit : Fin k→Vector Bool k→Record n→Bool) (causal : readsEarlier permit)
    (a b : Vector (Option (Departure n)) k) (c : ℕ) (before : ∀j : Fin k,j.val<c→a[j.val]=b[j.val])
    (t u : Fin k→Bool) (tickets : ∀j : Fin k,j.val<c→t j=u j) (x : Record n) :
    bitAgree c (voteBits permit a x t) (voteBits permit b x u) := by
  have run (js : List (Fin k)) (s v : Vector Bool k) (h : bitAgree c s v) :
      bitAgree c (js.foldl (fun s j=>ticketStep permit a x j s (t j)) s)
        (js.foldl (fun v j=>ticketStep permit b x j v (u j)) v) := by
    induction js generalizing s v with
    | nil=>exact h
    | cons j js ih=>
      apply ih
      intro i hi
      rw [get_ticket,get_ticket]
      by_cases ij : i=j
      · subst i
        have cc := causal j s v x (fun l hl=>h l (hl.trans hi))
        rw [before j hi,tickets j hi,cc,h j hi]
      · simp [ij,h i hi]
  exact run _ _ _ (fun _ _=>rfl)

end MatchingPTAS.CausalCall
