import MatchingPTAS.PrefixBank

/-! A finite bank of lazily created, permanently retired state machines.
The physically stored states are indexed only by the keys in a finite set.
No state is allocated for keys that have no surviving record. -/
namespace MatchingPTAS.WeightSparseBank
open Finset UnknownLength
variable {κ ρ σ : Type} [DecidableEq κ]

noncomputable def drawOn (S : Finset κ) (p : S → PMF σ) : PMF (S → σ) :=
  let a := Fintype.equivFin S
  (drawFamily (fun _ : Fin (Fintype.card S) => σ) (fun i => p (a.symm i))).map
    (fun y i => y (a i))

omit [DecidableEq κ] in
theorem drawOn_coord (S : Finset κ) (p : S → PMF σ) (i : S) {γ : Type} (f : σ → PMF γ) :
    (drawOn S p).bind (fun y => f (y i))=(p i).bind f := by
  unfold drawOn
  rw [PMF.bind_map]
  let a := Fintype.equivFin S
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using
    draw_coordinate (fun _ : Fin (Fintype.card S) => σ) (fun k => p (a.symm k)) (a i) f

structure Layout (κ : Type) where
  maximum : ℚ
  keys : Finset κ

structure Rules (κ ρ : Type) where
  value : ρ → ℚ
  hits : ρ → Finset κ
  enabled : ℚ → κ → Bool
  earlier : ∀ a b, a ≤ b → ∀ k, enabled b k → enabled a k

def update (r : Rules κ ρ) (l : Layout κ) (x : ρ) : Layout κ :=
  let hi := max l.maximum (r.value x)
  ⟨hi,(l.keys ∪ r.hits x).filter (fun k => r.enabled hi k)⟩

def shape (r : Rules κ ρ) (q : List ρ) : Layout κ := q.foldl (update r) ⟨0,∅⟩
theorem shape_append (r : Rules κ ρ) (q : List ρ) (x : ρ) : shape r (q++[x])=update r (shape r q) x := by
  simp [shape,List.foldl_append]

noncomputable def locate (init : PMF σ) (S : Finset κ) (z : S → σ) (k : κ) : PMF σ :=
  if h : k ∈ S then PMF.pure (z ⟨k,h⟩) else init

noncomputable def next (r : Rules κ ρ) (init : PMF σ) (step : κ → σ → ρ → PMF σ)
    (l : Layout κ) (z : l.keys → σ) (x : ρ) : PMF ((update r l x).keys → σ) :=
  drawOn _ (fun i => if i.val ∈ r.hits x then (locate init l.keys z i.val).bind (fun s => step i.val s x)
    else locate init l.keys z i.val)

noncomputable def readKey (r : Rules κ ρ) (init : PMF σ) (step : κ → σ → ρ → PMF σ) (k : κ) (q : List ρ) : PMF σ :=
  (q.filter (fun x => decide (k ∈ r.hits x))).foldl (fun p x => p.bind (fun a => step k a x)) init

structure State (κ σ : Type) where
  layout : Layout κ
  values : layout.keys → σ

def start : State κ σ := ⟨⟨0,∅⟩,fun k => (notMem_empty k.val k.property).elim⟩
noncomputable def advance (r : Rules κ ρ) (init : PMF σ) (step : κ → σ → ρ → PMF σ)
    (a : State κ σ) (x : ρ) : PMF (State κ σ) :=
  (next r init step a.layout a.values x).map (fun y => ⟨update r a.layout x,y⟩)
noncomputable def run (r : Rules κ ρ) (init : PMF σ) (step : κ → σ → ρ → PMF σ) (q : List ρ) :
    PMF (State κ σ) := q.foldl (fun μ x => μ.bind (fun a => advance r init step a x)) (PMF.pure start)
theorem run_append (r : Rules κ ρ) (init : PMF σ) (step : κ → σ → ρ → PMF σ) (q : List ρ) (x : ρ) :
    run r init step (q++[x])=(run r init step q).bind (fun a => advance r init step a x) := by
  simp [run,List.foldl_append]

theorem shape_law (r : Rules κ ρ) (init : PMF σ) (step : κ → σ → ρ → PMF σ) (q : List ρ) :
    ∀ a ∈ (run r init step q).support, a.layout=shape r q := by
  induction q using List.reverseRecOn with
  | nil => intro a ha; simpa [run,PMF.support_pure,start,shape] using congrArg State.layout (show a=start by simpa [run] using ha)
  | append_singleton q x ih =>
    intro a ha
    rw [run_append] at ha
    obtain ⟨s,hs,ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
    obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    rw [shape_append]
    exact congrArg (fun l => update r l x) (ih s hs)

theorem on_support_public {α γ : Type} (p : PMF α) (f h : α → PMF γ)
    (eq : ∀ x ∈ p.support, f x=h x) : p.bind f=p.bind h := by
  ext y; rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [eq x hx]
  · rw [(p.apply_eq_zero_iff x).mpr hx,zero_mul,zero_mul]

private theorem next_key (r : Rules κ ρ) (init : PMF σ) (step : κ → σ → ρ → PMF σ)
    (l : Layout κ) (z : l.keys → σ) (x : ρ) (k : κ)
    (enabled : r.enabled (update r l x).maximum k) :
    (next r init step l z x).bind (fun t => locate init (update r l x).keys t k) =
      if k ∈ r.hits x then (locate init l.keys z k).bind (fun a => step k a x)
      else locate init l.keys z k := by
  classical
  by_cases mem : k ∈ (update r l x).keys
  · let i : (update r l x).keys := ⟨k,mem⟩
    unfold next
    simp only [locate,dif_pos mem]
    simpa only [PMF.bind_pure,i,locate] using drawOn_coord (update r l x).keys
      (fun j => if j.val ∈ r.hits x then (locate init l.keys z j.val).bind (fun s => step j.val s x)
        else locate init l.keys z j.val) i PMF.pure
  · have old : k ∉ l.keys := fun h => mem (mem_filter.mpr ⟨mem_union_left _ h,enabled⟩)
    have hit : k ∉ r.hits x := fun h => mem (mem_filter.mpr ⟨mem_union_right _ h,enabled⟩)
    simp [locate,mem,old,hit,PMF.bind_const]

/-- A finally live key receives its full original ordered subsequence,
including any arrival at which the running maximum increased. -/
theorem full_subsequence (r : Rules κ ρ) (init : PMF σ) (step : κ → σ → ρ → PMF σ)
    (q : List ρ) (k : κ) (enabled : r.enabled (shape r q).maximum k) :
    (run r init step q).bind (fun a => locate init a.layout.keys a.values k)=readKey r init step k q := by
  classical
  induction q using List.reverseRecOn with
  | nil => simp [run,start,locate,readKey]
  | append_singleton q x ih =>
    have e : r.enabled (update r (shape r q) x).maximum k := by simpa only [shape_append] using enabled
    have prev := r.earlier _ _ (le_max_left (shape r q).maximum (r.value x)) k e
    rw [run_append,PMF.bind_bind]
    let get (a : State κ σ) := locate init a.layout.keys a.values k
    have law (a : State κ σ) (ha : a ∈ (run r init step q).support) :
        (advance r init step a x).bind get =
          if k ∈ r.hits x then (get a).bind (fun s => step k s x) else get a := by
      unfold advance
      rw [PMF.bind_map]
      exact next_key r init step a.layout a.values x k (shape_law r init step q a ha ▸ e)
    rw [on_support_public _ _ _ law]
    by_cases hit : k ∈ r.hits x
    · simp only [if_pos hit]
      rw [←PMF.bind_bind]
      change ((run r init step q).bind (fun a => locate init a.layout.keys a.values k)).bind _=_
      rw [ih prev]
      simp [readKey,List.filter_append,hit,List.foldl_append]
    · simp only [if_neg hit]
      change (run r init step q).bind (fun a => locate init a.layout.keys a.values k)=_
      rw [ih prev]
      simp [readKey,List.filter_append,hit]

end MatchingPTAS.WeightSparseBank
