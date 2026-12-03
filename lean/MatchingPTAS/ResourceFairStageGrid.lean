import MatchingPTAS.ResourceFairMachine
import MatchingPTAS.ResourceCommandGuard
import MatchingPTAS.ResourceNoPrecisionAbort
import MatchingPTAS.ResourceSerialVoteRate

/-! The address of a frozen-rate lookup uses the actual stage bound from
the schedule. It is independent of the magnitude needed for score numerators. -/
noncomputable section
namespace MatchingPTAS.Resources
variable {D A E U S n k cap b c : ℕ}

theorem separately_permitted (code : CopyCode n k cap b) (g : Fin k→Geometry)
    (w : Window k) (numeric : Permitted code D A E w) (stages : allowedGeom g S w) :
    Permitted code D A S w := by
  cases w with
  | candidates=>exact numeric
  | close | freeze=>exact stages
  | mark | reference | degrees=>trivial

theorem fair_grid_step (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (χ : PMF (Vector (Finset (Fin n)) b)) (retry : ℕ) (op : Op (Window k) (Record n))
    (s : Option (Frame n k cap b)) (old : optionGrid D A U S s)
    (perm : safeOp code D A S op) (pd : 0<D) (da : D≤A) :
    ∀z∈((frameAction code guard op s).fairLaw retry).support,optionGrid D A (U+clockCost op*A) S z := by
  intro z hz
  have ideal:=CoinPlan.fair_support retry (frameAction code guard op s) hz
  rw [frameAction_law code guard χ] at ideal
  cases s with
  | none=>
    have e:z=none:= (PMF.mem_support_pure_iff _ _).mp (by cases op <;> exact ideal)
    simp [e,optionGrid]
  | some f=>
    have raw : z∈((rawFrameOp code op f).map (fun t=>if guard t then some t else none)).support := by
      cases op <;> exact ideal
    obtain ⟨y,hy,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp raw
    split
    · exact grid_step code op f old perm pd da y hy
    · trivial

/-- Applies to every intermediate live prefix and every tested copy, even
if another copy later stops because of an archive cap. -/
theorem fair_grid_path (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (retry : ℕ) (ops : List (Op (Window k) (Record n)))
    (q : PMF (Option (Frame n k cap b))) (start : ∀z∈q.support,optionGrid D A U S z)
    (per : ∀o∈ops,safeOp code D A S o) (pd : 0<D) (da : D≤A) :
    ∀z∈(evalOps (fairProgram code guard colors retry) q ops).support,optionGrid D A (U+(ops.map clockCost).sum*A) S z := by
  induction ops generalizing q U with
  | nil=>simpa [evalOps] using start
  | cons op ops ih=>
    let q₁:=q.bind (fun s=>(frameAction code guard op s).fairLaw retry)
    have began : ∀z∈q₁.support,optionGrid D A (U+clockCost op*A) S z := by
      intro z hz;obtain ⟨s,hs,after⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
      exact fair_grid_step code guard colors.law retry op s (start s hs) (per op List.mem_cons_self) pd da z after
    have rest:=ih q₁ began (fun o ho=>per o (List.mem_cons_of_mem _ ho))
    dsimp only [q₁] at rest
    cases op <;> simpa only [evalOps,fairProgram,List.map_cons,List.sum_cons,Nat.add_mul,←Nat.add_assoc] using rest

theorem legal_rate_operands (code : CopyCode n k cap b) (f : Frame n k cap b) (grid : GridFrame D A U S f)
    (o : ℕ) (bounds : Bounds code o) (j : Fin k) (s : Departure n) (frozen : f.policies[j.val]=some s)
    (e : Edge n) :
    let p:=clippedChance (suffixChance (code.prefixRates j) s e)
    s.stages<2^(wordBits (S+1)) ∧ (∀i : Fin n,s.stamp[i.val]<2^(wordBits (S+1))) ∧
      p.num.toNat<2^(o+1) ∧ p.den<2^(o+1) := by
  intro p
  have h:=(grid j).2
  rw [frozen] at h
  have size:= (wordBounds (S+1) (by omega)).1
  have den : p.den≤2^o:=bounds.suffix j s e
  have next : 2^o<2^(o+1):=by rw [pow_succ];have:=Nat.two_pow_pos o;omega
  have unit : (p.num:ℚ)/(p.den:ℚ)≤1:=by rw [Rat.num_div_den];exact min_le_left ..
  have hi : p.num≤(p.den:ℤ) := by
    exact_mod_cast (div_le_one (by exact_mod_cast p.den_pos)).mp unit
  have num : p.num.toNat≤p.den:=by omega
  exact ⟨(Nat.lt_succ_of_le h.1).trans_le size,fun i=>(Nat.lt_succ_of_le (h.2 i)).trans_le size,
    (num.trans den).trans_lt next,den.trans_lt next⟩

theorem rate_table_size (S : ℕ) :
    let u:=wordBits (S+1)
    2^((u+u)+u)≤8*(S+1)^3 := by
  intro u
  have h : 2^u≤2*(S+1):=(wordBounds (S+1) (by omega)).2
  rw [pow_add,pow_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul h h) h).trans_eq (by ring)

end MatchingPTAS.Resources
