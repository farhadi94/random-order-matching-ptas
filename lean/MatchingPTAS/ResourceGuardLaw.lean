import MatchingPTAS.ResourceGuardAccept

/-! # Removing precision aborts from the physical execution law -/
namespace MatchingPTAS.Resources
variable {n k cap b D A U S w : ℕ}

def shapeGuard (f : Frame n k cap b) : Bool :=
  decide (∀j : Fin k,scratchAlive f.scratch[j.val]=true ∧ isStopped f.boxes[j.val]=false)

private theorem support_bind_eq {X Y : Type} (q : PMF X) (f g : X→PMF Y)
    (eq : ∀x∈q.support,f x=g x) : q.bind f=q.bind g := by
  rw [←PMF.bindOnSupport_eq_bind q f,←PMF.bindOnSupport_eq_bind q g]
  apply congrArg (PMF.bindOnSupport q)
  funext x hx;exact eq x hx

private theorem support_map_eq {X Y : Type} (q : PMF X) (f g : X→Y)
    (eq : ∀x∈q.support,f x=g x) : q.map f=q.map g := by
  apply support_bind_eq;intro x hx;exact congrArg PMF.pure (eq x hx)

theorem guard_same (f : Frame n k cap b) (g : GridFrame D A U S f) (pd : 0<D)
    (d : D<2^w) (a : A<2^w) (u : U<2^w) (s : S<2^w) : frameGuard w f=shapeGuard f := by
  apply Bool.eq_iff_iff.mpr
  rw [grid_guard f g pd d a u s]
  unfold Structural shapeGuard;exact decide_eq_true_iff.symm

def optionGrid (D A U S : ℕ) : Option (Frame n k cap b)→Prop
  | none=>True
  | some s=>GridFrame D A U S s

theorem guards_step (code : CopyCode n k cap b) (χ : PMF (Vector (Finset (Fin n)) b))
    (o : Op (Window k) (Record n)) (per : safeOp code D A S o)
    (z : Option (Frame n k cap b)) (old : optionGrid D A U S z) (pd : 0<D)
    (da : D≤A) (d : D<2^w) (a : A<2^w) (u : U+clockCost o*A<2^w) (s : S<2^w) :
    let f:=opKernel (copyProgram code χ (frameGuard w)) o z
    let g:=opKernel (copyProgram code χ shapeGuard) o z
    f=g ∧ ∀y∈g.support,optionGrid D A (U+clockCost o*A) S y := by
  intro f g
  cases z with
  | none=>
    cases o <;> refine ⟨rfl,?_⟩ <;> intro y hy <;> obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hy <;> trivial
  | some t=>
    let p:=rawFrameOp code o t
    have good (x : Frame n k cap b) (hx : x∈p.support) := grid_step code o t old per pd da x hx
    have fe : f=p.map (fun x=>if frameGuard w x then some x else none) := by cases o <;> rfl
    have ge : g=p.map (fun x=>if shapeGuard x then some x else none) := by cases o <;> rfl
    rw [fe,ge];constructor
    · apply support_map_eq;intro x hx;rw [guard_same x (good x hx) pd d a u s]
    · intro y hy;obtain ⟨x,hx,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hy
      split
      · exact good x hx
      · trivial

/-- Equality holds for any prefix or sublist of permitted commands, with no
assumption that its final instruction closes or freezes a stage. It compares
the entire resulting state law, so the same holds for its EOF decoder. -/
theorem precision_guard_law (code : CopyCode n k cap b) (χ : PMF (Vector (Finset (Fin n)) b))
    (ops : List (Op (Window k) (Record n))) (per : ∀o∈ops,safeOp code D A S o)
    (q : PMF (Option (Frame n k cap b))) (start : ∀x∈q.support,optionGrid D A U S x)
    (pd : 0<D) (da : D≤A) (d : D<2^w) (a : A<2^w) (s : S<2^w)
    (whole : U+(ops.map clockCost).sum*A<2^w) :
    evalOps (copyProgram code χ (frameGuard w)) q ops=evalOps (copyProgram code χ shapeGuard) q ops := by
  induction ops generalizing U q with
  | nil=>rfl
  | cons o os ih=>
    have next : U+clockCost o*A<2^w := by
      simp only [List.map_cons,List.sum_cons,Nat.add_mul] at whole;omega
    have e (x : Option (Frame n k cap b)) (hx : x∈q.support) :=
      guards_step code χ o (per o (by simp)) x (start x hx) pd da d a next s
    let f:=opKernel (copyProgram code χ (frameGuard w)) o
    let g:=opKernel (copyProgram code χ shapeGuard) o
    have eq : q.bind f=q.bind g := support_bind_eq q f g (fun x hx=>(e x hx).1)
    have left : evalOps (copyProgram code χ (frameGuard w)) q (o::os)=
        evalOps (copyProgram code χ (frameGuard w)) (q.bind f) os := by cases o <;> rfl
    have right : evalOps (copyProgram code χ shapeGuard) q (o::os)=
        evalOps (copyProgram code χ shapeGuard) (q.bind g) os := by cases o <;> rfl
    rw [left,right,eq]
    apply ih (fun x hx=>per x (by simp [hx])) _ (U:=U+clockCost o*A)
    · intro y hy;obtain ⟨x,hx,hy⟩:=(PMF.mem_support_bind_iff _ _ _).mp hy
      exact (e x hx).2 y hy
    · simpa [Nat.add_mul,Nat.add_assoc] using whole

end MatchingPTAS.Resources
