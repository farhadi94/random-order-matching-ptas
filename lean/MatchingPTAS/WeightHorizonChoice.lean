import MatchingPTAS.WeightSmallReader
import MatchingPTAS.ResourceSerialROM

/-! A known public horizon chooses the small buffer or the sampler. A
binary comparison and a single word multiplexer implement both the branch
and the cap on the horizon passed to the sampler. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength

def chooseHorizon {w : ℕ} (limit guess maximum : Word w) : WithGates (Bool×Word w) :=
  let branch:=difference limit guess
  let capped:=difference maximum guess
  let select:=muxWord capped.result.2 guess maximum
  ⟨(branch.result.2,select.result),branch.gates+capped.gates+select.gates⟩

theorem choose_horizon {w : ℕ} (limit guess top : Word w) :
    let c:=chooseHorizon limit guess top
    (c.result.1=true ↔ val guess≤val limit) ∧ val c.result.2=min (val guess) (val top) ∧ c.gates=16*w := by
  intro c
  have branch:=difference_spec limit guess
  have cap:=difference_spec top guess
  have select:=muxWord_exact (difference top guess).result.2 guess top
  refine ⟨branch.1,?_,?_⟩
  · change val (muxWord _ _ _).result=_
    rw [select.1]
    by_cases small:val guess≤val top
    · rw [cap.1.mpr small];simp [min_eq_left small]
    · rw [Bool.eq_false_iff.mpr (fun h=>small (cap.1.mp h))];simp [min_eq_right (le_of_not_ge small)]
  · change (difference limit guess).gates+(difference top guess).gates+(muxWord _ _ _).gates=16*w
    rw [branch.2.2,cap.2.2,select.2];omega

theorem RoutedChild.enlarge {n b : ℕ} (A : Labeled n) (r : ChildReader A) {S W P S' W' P' : ℕ}
    (c : RoutedChild (b:=b) A r.resident r.start r.step S W P) (s : S≤S') (w : W≤W') (p : P≤P') :
    RoutedChild (b:=b) A r.resident r.start r.step S' W' P' := by
  have bound {α} (q : PMF (MeteredChild α)) (lim : childLimit q S W P) : childLimit q S' W' P':=by
    intro z h
    obtain ⟨u,v,d⟩:=lim z h
    exact ⟨u.trans s,v.trans w,d.trans p⟩
  refine ⟨c.starts,bound _ c.startCost,fun g gi xs len src z hz=>(c.stored g gi xs len src z hz).trans s,?_⟩
  intro g gi xs len src z hz e he
  obtain ⟨law,used⟩:=c.receives g gi xs len src z hz e he
  exact ⟨law,bound _ used⟩

def transportReader {n : ℕ} {A B : Labeled n} (eq : A=B) (r : ChildReader A) : ChildReader B := eq ▸ r

private theorem transport_cost {n b : ℕ} {A B : Labeled n} (eq : A=B) (r : ChildReader A)
    (S W P : ℕ) (c : RoutedChild (b:=b) A r.resident r.start r.step S W P) :
    let u:=transportReader eq r
    RoutedChild (b:=b) B u.resident u.start u.step S W P := by
  cases eq
  exact c

def chooseReader {n w : ℕ} (threshold L W N : ℕ) (big : ℕ → Labeled n)
    (limit guess top : Word w) (lim : val limit=2*n*threshold) (size : val guess=N) (maximum : val top=n*n)
    (short : ChildReader (bufferedBranch n (2*n*threshold) L W)) (long : ∀j,j≤n*n → ChildReader (big j)) :
    ChildReader (byHorizon n threshold L W big N) := by
  let c:=chooseHorizon limit guess top
  have good : c.result.1=true ↔ N≤2*n*threshold:=by simpa only [size,lim] using (choose_horizon limit guess top).1
  have bounded : val c.result.2=min N (n*n):=by simpa only [size,maximum] using (choose_horizon limit guess top).2.1
  exact if e:c.result.1=true then
    transportReader (by rw [byHorizon,if_pos (good.mp e)]) short
  else
    transportReader (by rw [byHorizon,if_neg (fun h=>e (good.mpr h)),bounded]) (long (val c.result.2) (bounded ▸ Nat.min_le_right N (n*n)))

theorem choose_reader_cost {n b w : ℕ} (threshold L W N : ℕ) (big : ℕ → Labeled n)
    (limit guess top : Word w) (lim : val limit=2*n*threshold) (size : val guess=N) (maximum : val top=n*n)
    (short : ChildReader (bufferedBranch n (2*n*threshold) L W)) (long : ∀j,j≤n*n → ChildReader (big j))
    (S work P : ℕ) (small : RoutedChild (b:=b) _ short.resident short.start short.step S work P)
    (large : ∀j (h:j≤n*n),RoutedChild (b:=b) _ (long j h).resident (long j h).start (long j h).step S work P) :
    let r:=chooseReader threshold L W N big limit guess top lim size maximum short long
    RoutedChild (b:=b) _ r.resident r.start r.step S work P := by
  intro r
  have spec:=choose_horizon limit guess top
  simp only [size,lim,maximum] at spec
  by_cases cond:N≤2*n*threshold
  · have e:=spec.1.mpr cond
    dsimp only [r,chooseReader]
    rw [dif_pos e]
    exact transport_cost _ short S work P small
  · have e:=fun h=>cond (spec.1.mp h)
    dsimp only [r,chooseReader]
    rw [dif_neg e]
    apply transport_cost
    exact large _ (spec.2.1 ▸ Nat.min_le_right N (n*n))

end MatchingPTAS.WeightBlocks
