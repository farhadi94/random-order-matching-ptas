import MatchingPTAS.ResourceCoinCompiler
import MatchingPTAS.ResourcePhysicalQuotas

/-! # Composing bounded random-bit programs and their exact semantic laws -/
namespace MatchingPTAS.Resources
namespace CoinPlan
variable {A B : Type} {U V : ℕ}

def bump {U : ℕ} : CoinPlan A U→CoinPlan A (U+1)
  | .done x=>.done x
  | .request a d ha hd nx=>.request a d ha hd (fun b=>(nx b).bump)

def pad (x : CoinPlan A U) : (k : ℕ)→CoinPlan A (U+k)
  | 0=>x
  | k+1=>(pad x k).bump

def mapPlan {U : ℕ} (x : CoinPlan A U) (f : A→B) : CoinPlan B U :=
  match x with
  | .done a=>.done (f a)
  | .request a d ha hd nx=>.request a d ha hd (fun b=>(nx b).mapPlan f)

def thenPlan {U : ℕ} (x : CoinPlan A U) (f : A→CoinPlan B V) : CoinPlan B (V+U) :=
  match x with
  | .done a=>(f a).pad _
  | .request a d ha hd nx=>.request a d ha hd (fun b=>(nx b).thenPlan f)

def liftTo (x : CoinPlan A U) (h : U≤V) : CoinPlan A V :=
  (Nat.add_sub_of_le h) ▸ x.pad (V-U)

noncomputable def law {U : ℕ} (x : CoinPlan A U) : PMF A :=
  match x with
  | .done a=>.pure a
  | .request a d _ _ nx=>(coin ((a:ℚ)/d)).bind (fun b=>(nx b).law)

@[simp] theorem law_mapPlan (x : CoinPlan A U) (f : A→B) :
    (x.mapPlan f).law=x.law.map f := by
  induction x with
  | done a=>simp only [mapPlan,law,PMF.pure_map]
  | request a d h p nx ih=>simp only [mapPlan,law,ih,PMF.map_bind]

@[simp] theorem law_bump (x : CoinPlan A U) : x.bump.law=x.law := by
  induction x with
  | done a=>rfl
  | request a d h p nx ih=> simp only [bump,law,ih]

@[simp] theorem law_pad (x : CoinPlan A U) (k : ℕ) : (x.pad k).law=x.law := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [pad,ih]

@[simp] theorem law_cast (x : CoinPlan A U) (e : U=V) : (e ▸ x).law=x.law := by cases e;rfl

theorem law_lift (x : CoinPlan A U) (h : U≤V) : (x.liftTo h).law=x.law := by
  simp only [liftTo,law_cast,law_pad]

@[simp] theorem law_then (x : CoinPlan A U) (f : A→CoinPlan B V) :
    (x.thenPlan f).law=x.law.bind (fun a=>(f a).law) := by
  induction x with
  | done a=>simp [thenPlan,law]
  | request a d h p nx ih=>simp only [thenPlan,law,ih,PMF.bind_bind]

end CoinPlan
variable {A B : Type} {U V : ℕ}

private theorem clip_repr (p : ℚ) : ((clippedChance p).num.toNat:ℚ)/(clippedChance p).den=clippedChance p := by
  have h : 0≤(clippedChance p).num := Rat.num_nonneg.mpr (le_min (by norm_num) (le_max_left _ _))
  rw [←Int.cast_natCast,Int.toNat_of_nonneg h,Rat.num_div_den]

private theorem coin_clipped (p : ℚ) : coin (clippedChance p)=coin p := by
  have h : clippedChance (clippedChance p)=clippedChance p := by
    change min 1 (max 0 (clippedChance p))=clippedChance p
    rw [max_eq_right (show 0≤clippedChance p from le_min (by norm_num) (le_max_left _ _)),
      min_eq_right (show clippedChance p≤1 from min_le_left ..)]
  simp only [coin,h]

@[simp] theorem ratNode_law (p : ℚ) (f : Bool→CoinPlan A U) :
    (ratNode p f).law=(coin p).bind (fun b=>(f b).law) := by
  simp only [ratNode,CoinPlan.law,clip_repr,coin_clipped]

private theorem coinlaw_success (p : ℚ) (k : Bool→PMF A) (event : A→Bool) :
    (((coin p).bind k).map event true).toReal=
      (clippedChance p:ℝ)*(((k true).map event) true).toReal+
      (1-(clippedChance p:ℝ))*(((k false).map event) true).toReal := by
  rw [PMF.map_bind]
  exact mixed_choice p _ _

theorem tree_event_law (x : CoinPlan A U) (event : A→Bool) :
    x.exactMean (fun a=>if event a then 1 else 0)=(x.law.map event true).toReal := by
  induction x with
  | done a=>simp only [CoinPlan.exactMean,CoinPlan.law,PMF.pure_map];cases h : event a <;> simp [PMF.pure_apply]
  | request a d ha hd nx ih=>
    have h : clippedChance ((a:ℚ)/d)=(a:ℚ)/d := by
      have l : (0:ℚ)≤(a:ℚ)/d := by positivity
      have r : (a:ℚ)/d≤1 := (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast ha)
      rw [clippedChance,max_eq_right l,min_eq_right r]
    simp only [CoinPlan.exactMean,CoinPlan.law,coinlaw_success,h,Rat.cast_div,Rat.cast_natCast,ih]

theorem full_tree_timeout (x : CoinPlan A U) (event : A→Bool) (t : ℕ) :
    (x.law.map event true).toReal-U*(1/2:ℝ)^t≤x.cappedMean t (fun a=>if event a then 1 else 0) := by
  rw [←tree_event_law]
  apply (CoinPlan.adaptive_timeout _ _ _ _).2.2;intro a;split <;> norm_num

/-- A tree for any ordered list of one-bit updates, using a bias that may be
chosen from the current state. -/
theorem step_tree_law {X : Type} (prob : X→A→ℚ) (f : X→A→Bool→A) (xs : List X) (s : A) :
    (stepTree prob f xs s).law=choiceLaw prob f xs (.pure s) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    rw [stepTree,ratNode_law]
    change _=choiceLaw prob f xs ((PMF.pure s).bind _)
    rw [PMF.pure_bind,←PMF.bind_pure_comp,choice_bind]
    simp only [ih,Function.comp_apply]

end MatchingPTAS.Resources
