import MatchingPTAS.ResourceFrozenRules
import MatchingPTAS.ResourceTape

/-! # Finite random-bit decision trees for physical replay and frozen-rule votes -/
namespace MatchingPTAS.Resources
variable {A X : Type}

set_option linter.deprecated false

private theorem clip_bounds (q : ℚ) : 0≤clippedChance q ∧ clippedChance q≤1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left ..⟩

/-- The branch numerator and denominator are integers read directly from the
current rational probability. Every branch executes at most one coin request. -/
def ratNode {N : ℕ} (q : ℚ) (f : Bool→CoinPlan A N) : CoinPlan A (N+1) :=
  let p := clippedChance q
  have hnum : p.num.toNat≤p.den := by
    have h : (p.num:ℚ)/(p.den:ℚ)≤1 := by rw [Rat.num_div_den];exact (clip_bounds q).2
    have hd : 0<(p.den:ℚ) := by exact_mod_cast p.den_pos
    have lower := (div_le_one hd).mp h
    have : p.num≤(p.den:ℤ) := by exact_mod_cast lower
    omega
  .request p.num.toNat p.den hnum p.den_pos f

def stepTree (prob : X→A→ℚ) (update : X→A→Bool→A) : (xs : List X)→A→CoinPlan A xs.length
  | [],s=>.done s
  | x::xs,s=>ratNode (prob x s) (fun z=>stepTree prob update xs (update x s z))

noncomputable def choiceLaw (prob : X→A→ℚ) (update : X→A→Bool→A) (xs : List X) (s : PMF A) : PMF A :=
  xs.foldl (fun q x=>q.bind (fun a=>(coin (prob x a)).map (update x a))) s

private theorem coin_true (p : ℚ) : ((coin p) true).toReal=clippedChance p := by
  unfold coin;dsimp only [];erw [PMF.bernoulli_apply];rfl

private theorem coin_false (p : ℚ) : ((coin p) false).toReal=1-(clippedChance p:ℝ) := by
  let q : NNReal := ⟨(clippedChance p:ℝ),by exact_mod_cast (clip_bounds p).1⟩
  have leq : q≤1 := by apply NNReal.coe_le_coe.mp;change (clippedChance p:ℝ)≤1;exact_mod_cast (clip_bounds p).2
  change (((PMF.bernoulli q leq) false).toReal)=_
  rw [PMF.bernoulli_apply];exact NNReal.coe_sub leq

private theorem choiceMean (p : ℚ) {N} (f : Bool→CoinPlan A N) (out : A→ℝ) :
    (ratNode p f).exactMean out=(clippedChance p:ℝ)*(f true).exactMean out+
      (1-(clippedChance p:ℝ))*(f false).exactMean out := by
  have h : 0≤(clippedChance p).num := Rat.num_nonneg.mpr (clip_bounds p).1
  have repr : ((clippedChance p).num.toNat:ℝ)/(clippedChance p).den=clippedChance p := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg h,Rat.cast_def]
  simp only [ratNode,CoinPlan.exactMean,repr]

theorem mixed_choice {O : Type} (p : ℚ) (go : Bool→PMF O) (out:O) :
    (((coin p).bind go) out).toReal=(clippedChance p:ℝ)*(go true out).toReal+
      (1-(clippedChance p:ℝ))*(go false out).toReal := by
  rw [PMF.bind_apply,tsum_fintype,Fintype.sum_bool,ENNReal.toReal_add
    (ENNReal.mul_ne_top ((coin p).apply_ne_top _) ((go _).apply_ne_top _))
    (ENNReal.mul_ne_top ((coin p).apply_ne_top _) ((go _).apply_ne_top _))]
  simp [ENNReal.toReal_mul,coin_true,coin_false]

theorem choice_bind {I : Type} (prob : X→A→ℚ) (u : X→A→Bool→A) (xs : List X) (q : PMF I) (f : I→PMF A) :
    choiceLaw prob u xs (q.bind f)=q.bind (fun i=>choiceLaw prob u xs (f i)) := by
  induction xs generalizing f with
  | nil=>rfl
  | cons x xs ih=>simp only [choiceLaw,List.foldl_cons,PMF.bind_bind] at *;exact ih _

theorem tree_output (prob : X→A→ℚ) (u : X→A→Bool→A) (xs : List X) (s out : A) [DecidableEq A] :
    (stepTree prob u xs s).exactMean (fun a=>if a=out then 1 else 0)=
    ((choiceLaw prob u xs (.pure s)) out).toReal := by
  induction xs generalizing s with
  | nil=>
    by_cases h : out=s
    · subst s;simp [stepTree,CoinPlan.exactMean,choiceLaw,PMF.pure_apply]
    · simp [stepTree,CoinPlan.exactMean,choiceLaw,PMF.pure_apply,h,Ne.symm h]
  | cons x xs ih=>
    rw [stepTree,choiceMean]
    change _=((choiceLaw prob u xs ((PMF.pure s).bind _)) out).toReal
    rw [PMF.pure_bind,←PMF.bind_pure_comp,choice_bind,mixed_choice]
    simp only [Function.comp_apply,ih]

theorem tree_resource (prob : X→A→ℚ) (u : X→A→Bool→A) (xs : List X) (s out : A) [DecidableEq A] (t : ℕ) :
    ((choiceLaw prob u xs (.pure s)) out).toReal-xs.length*(1/2:ℝ)^t≤
      (stepTree prob u xs s).cappedMean t (fun a=>if a=out then 1 else 0) := by
  rw [←tree_output]
  apply (CoinPlan.adaptive_timeout _ _ _ _).2.2
  intro a;split <;> norm_num

def voteProbability {n k} (permit : Fin k→Vector Bool k→Record n→Bool) (r : Fin k→ℕ→ℚ)
    (rules : Vector (Option (Departure n)) k) (x : Record n) (j : Fin k) (bits : Vector Bool k) : ℚ :=
  match rules[j.val] with
  | none=>0
  | some f=>if permit j bits x then suffixChance (r j) f x.edge else 0

def voteUpdate {n k} (permit : Fin k→Vector Bool k→Record n→Bool)
    (rules : Vector (Option (Departure n)) k) (x : Record n) (j : Fin k) (bits : Vector Bool k) (z : Bool) :=
  if rules[j.val].isSome && permit j bits x then bits.set j.val z else bits

theorem execute_votes {n k} (permit : Fin k→Vector Bool k→Record n→Bool) (r : Fin k→ℕ→ℚ)
    (rules : Vector (Option (Departure n)) k) (x : Record n) :
    choiceLaw (voteProbability permit r rules x) (voteUpdate permit rules x) (List.finRange k)
      (.pure (Vector.replicate k false))=voteSet permit r rules x := by
  unfold choiceLaw voteSet
  congr 1
  funext q j
  congr 1
  funext b
  cases eq : rules[j.val] with
  | none=>
    have u : voteUpdate permit rules x j b=(fun _=>b) := by funext z;simp [voteUpdate,eq]
    simp [voteProbability,voteOne,eq,u,PMF.map,Function.comp_def]
  | some f=>
    by_cases h : permit j b x=true
    · have u : voteUpdate permit rules x j b=(fun z=>b.set j.val z) := by funext z;simp [voteUpdate,eq,h]
      simp [voteProbability,voteOne,eq,h,u]
    · have u : voteUpdate permit rules x j b=(fun _=>b) := by funext z;simp [voteUpdate,eq,h]
      simp [voteProbability,voteOne,eq,h,u,PMF.map,Function.comp_def]

theorem execute_replay {n} (p : ℚ) (xs : List (Record n)) :
    choiceLaw (fun _ _=>p) (fun x a z=>if z then x::a else a) xs (.pure [])=replayCoins p xs := rfl

end MatchingPTAS.Resources
